"""Terminal answers to nonnegative shocks before saturation, exact arithmetic.
Downward questions use x -> W-x and d -> -d. No dependence on old project code.
"""
from itertools import product, combinations
from random import Random
from fractions import Fraction
from math import comb
from collections import Counter

def clip(x,w):
    return max(0,min(w,x))

def run(word,w,z,shocks=()):
    if not shocks:shocks=(0,)*len(word)
    assert len(word)==len(shocks)
    for d,e in zip(word,shocks):
        z=clip(z+d+e,w)
    return z

def details(word,w,z):
    a=[]
    for d in word:
        v=z+d
        z=clip(v,w)
        a.append((w-z,max(0,-v)))
    return z,a

def profile(word,w,z,B=None):
    """Dense backwards record. B=None has no sum constraint. Length is public."""
    end,a=details(word,w,z)
    limit=w if B is None else B
    losses=0
    out=[]
    for h,l in reversed(a):
        if h==0 or (B is not None and l+losses>=B):break
        c=min(h,limit)
        if B is not None:c=min(c,B-l)
        assert c>0
        out.append((c,l))
        limit=c+l
        losses+=l
    return end,tuple(out)

def eval_profile(p,e):
    end,a=p
    y=0
    for (c,l),x in zip(reversed(a),e[len(e)-len(a):]):
        y=min(c,max(0,y+x-l))
    return end+y

def distinguish(pa,pb,n,B=None):
    """Construct a witness for every pair of unequal signatures; equal -> None."""
    if pa==pb:return None
    (za,a),(zb,b)=pa,pb
    e=[0]*n
    if za!=zb:return tuple(e)
    k=0
    while k<min(len(a),len(b)) and a[k]==b[k]:k+=1
    left=None if len(a)==k else a[k]
    right=None if len(b)==k else b[k]
    # Pick the smaller loss or, for equal losses, the larger cap.
    c,l=min((v for v in (left,right) if v is not None),key=lambda p:(p[1],-p[0]))
    e[n-k-1]=l+c
    hi=c
    lo=0
    for v in (left,right):
        if v and v!=(c,l):
            lo=min(v[0],max(0,l+c-v[1]))
    assert hi>lo
    if k:
        # Enough to keep the higher path at a positive level after all losses.
        L=sum(y for _,y in a[:k])
        eps=min(hi-lo,min(x for x,_ in a[:k]))
        if B is not None:eps=min(eps,B-L-l)
        assert eps>0
        for j in range(k-1,-1,-1):
            cap,loss=a[j]
            t=max(0,eps+loss-hi)
            e[n-j-1]=t
            lo=min(cap,max(0,lo+t-loss))
            hi=min(cap,max(0,hi+t-loss))
            assert hi>lo
    assert B is None or sum(e)<=B
    assert eval_profile(pa,e)!=eval_profile(pb,e)
    return tuple(e)

def gamma(d):
    assert d>0
    return '0'*(d.bit_length()-1)+bin(d)[2:]

def encode(p,n,w,B):
    """Sparse backwards record. Integer grid, n,w,B known. Zero loss and
    zero drop at an implicit position represent an omitted step."""
    z,a=p
    prev=0
    K=B
    loss=cost=0
    records=[]
    for j,(c,l) in enumerate(a,1):
        r=K-c
        if r or l:
            records.append(gamma(j-prev)+'1'*r+'0'+'1'*l+'0')
            prev=j
        K=c+l
        loss+=l
        cost+=r
    assert cost<=B+loss and (loss<B or B==0)
    bits=(format(z,'0%db'%w.bit_length()) if w else '')+gamma(len(a)+1)+gamma(len(records)+1)+''.join(records)
    return bits,len(records),cost,loss

def decode(bits,n,w,B):
    pos=w.bit_length()
    z=int(bits[:pos] or '0',2)
    def unary():
        nonlocal pos
        old=pos
        while bits[pos]=='1':pos+=1
        pos+=1
        return pos-old-1
    def integer():
        nonlocal pos
        old=pos
        while bits[pos]=='0':pos+=1
        end=pos+1+pos-old
        d=int(bits[pos:end],2)
        pos=end
        return d
    m=integer()-1
    t=integer()-1
    out=[]
    prev=0
    K=B
    for j in range(t):
        gap=integer()
        out.extend([(K,0)]*(gap-1))
        drop=unary()
        loss=unary()
        out.append((K-drop,loss))
        K=K-drop+loss
        prev+=gap
    out.extend([(K,0)]*(m-prev))
    assert pos==len(bits) and len(out)==m<=n
    return z,tuple(out)

def shocks(n,B):
    if n==0:
        yield ()
    else:
        for a in range(B+1):
            for tail in shocks(n-1,B-a):yield (a,)+tail

def audit():
    # No code of the previous study is imported.  One-sided answers on each
    # integer simplex are compared with the EXACT partition from the profile.
    tested=pairs=rows=0
    classes=Counter()
    for w in range(1,5):
        for z in range(w+1):
            for n in range(1,5):
                words=list(product((-2,0,1),repeat=n))
                for B in range(0,6):
                    e=list(shocks(n,B))
                    assert len(e)==comb(n+B,n)
                    ans_to_p={}
                    p_to_ans={}
                    for a in words:
                        p=profile(a,w,z,B)
                        bits,_,_,_=encode(p,n,w,B)
                        assert decode(bits,n,w,B)==p
                        v=tuple(run(a,w,z,q) for q in e)
                        assert v==tuple(eval_profile(p,q) for q in e)
                        assert ans_to_p.setdefault(v,p)==p and p_to_ans.setdefault(p,v)==v
                        tested+=len(e)
                        rows+=1
                    classes[str(B)]+=len(ans_to_p)
                # For unlimited real shocks a single coordinate never needs
                # more than w+2. Verify all unequal profiles via a common test.
                pp={profile(a,w,z):a for a in words}
                for q,r in combinations(pp,2):
                    ee=distinguish(q,r,n)
                    assert run(pp[q],w,z,ee)!=run(pp[r],w,z,ee)
                    pairs+=1
    # Separately stress the inverse construction for arbitrary records,
    # both finite and unbounded; force equal terminal values often.
    rng=Random(20261220)
    counts=Counter()
    for t in range(22000):
        n=rng.randrange(1,42)
        w=rng.randrange(1,50)
        z=rng.randrange(w+1)
        B=None if t%3==0 else rng.randrange(0,110)
        # Shared tails with a mix of losses and unbounded overshoots.
        a=[rng.randrange(-11,10) for _ in range(n)]
        b=a.copy()
        r=rng.randrange(1,n+1)
        for j in range(r):
            b[j]+=rng.choice((-17,-3,0,4,9,w+5))
        if t%2 and sum(b[:r])!=sum(a[:r]):
            b[r-1]+=sum(a[:r])-sum(b[:r])
        if t%7==0:
            den=rng.randint(2,9)
            a,b=([Fraction(d,den) for d in v] for v in (a,b))
            if B is not None:B=Fraction(B,den)
        u,v=profile(a,w,z,B),profile(b,w,z,B)
        witness=distinguish(u,v,n,B)
        key='unlimited' if B is None else 'budget'
        if witness is not None:
            assert min(witness)>=0 and (B is None or sum(witness)<=B)
            assert run(a,w,z,witness)!=run(b,w,z,witness)
            counts[key+('_sameEnd' if u[0]==v[0] else '_differentEnd')]+=1
        else:
            e=[0]*n
            remaining=(w+30)*n if B is None else B
            for j in range(rng.randrange(n+1)):
                i=rng.randrange(n)
                y=min(remaining,rng.randrange(1,w+10))
                e[i]+=y
                remaining-=y
            assert run(a,w,z,e)==run(b,w,z,e)==eval_profile(v,e)
            counts[key+'_equal']+=1
    # Long sparse examples with increasing width, not just the 17-state grid.
    demos=[]
    for n,w,B in [(509,1000,23),(10007,20000,80),(40001,300000,32),(131071,16,200)]:
        word=tuple((-1 if i%541==0 else 0) for i in range(n))
        pr=profile(word,w,0,B)
        bits,t,drop,l=encode(pr,n,w,B)
        assert decode(bits,n,w,B)==pr
        demos.append(dict(n=n,w=w,B=B,records=t,bits=len(bits),drop=drop,totalLoss=l))
    a,b=(-2,-2),(0,-2)
    assert all(run(a,1,0,e)==run(b,1,0,e) for e in [(i,0) for i in range(5)]+[(0,i) for i in range(5)])
    return dict(integerRows=rows,integerEvaluations=tested,distinctProfilesSummedByBudget=dict(classes),
        unboundedWitnessPairs=pairs,randomTrials=dict(sorted(counts.items())),sparse=demos,
        twoStep=dict(w=1,z=0,words=[a,b],test=[1,2],answers=[run(t,1,0,(1,2)) for t in (a,b)]))
if __name__=='__main__':print(audit())
