"""Exactly k same-sign neutralizations, two-letter alphabet.
Build words and a *common surviving mask* for each conflicting pair.
"""
from itertools import product,combinations
from math import comb
from replicate import play,prefix_query,build

def decide(h,S,c,d):
    assert len(S)==d and all(0<=j<len(h) for j in S)
    loc=set(range(len(h)))-set(S)
    assert all(h[j]==c for j in loc)
    y=play(h,loc)
    assert y==play(''.join(h[i] for i in sorted(S)))
    return y

def words(c,k,d,t):
    g=len(t);h=k//g-4
    assert d>=7*g+4 and h>=2
    t1,t2=('++++++','+-+-+') if c=='+' else ('----','-+-+-+-')
    v='-' if c=='+' else '+'
    end='' if c=='+' else '+'
    pad=k+d-g*(11+h)-len(end)
    assert pad>=d-7*g-4
    start=c*pad
    pos=[]
    for j in t:
        assert 0<=j<h
        pos.append(len(start))
        start+=t1+c*j+v+c*(h-1-j)+t2
    return start+end,pos,h

def query(c,k,d,i,pairs):
    # pairs[j] are two distinct candidate slots; all other slots are removed.
    g=len(pairs)
    w,pos,h=words(c,k,d,(0,)*g)
    left=6 if c=='+' else 4
    suffix=(1,3,4) if c=='+' else (1,3,5,6)
    common=(0,1,2,3,4) if c=='+' else (1,2,3,4,5)
    S=set(range(d-7*g-4))
    if c=='-': S.add(len(w)-1)
    for j,(x,y) in enumerate(pairs):
        p=pos[j]
        if j==i:S.update(range(p,p+left))
        S.update((p+left+x,p+left+y))
        for z in (suffix if j==i else common):
            S.add(p+left+h+z)
    return S

def determin(c,k,d,g):
    h=k//g-4
    A={t:words(c,k,d,t)[0] for t in product(range(h),repeat=g)}
    count=0
    for x,y in combinations(A,2):
        i=max(j for j in range(g) if x[j]!=y[j])
        pairs=[(j,(j+1)%h) if j==l else (j,l) for j,l in zip(x,y)]
        S=query(c,k,d,i,pairs)
        vals=[decide(A[t],S,c,d) for t in (x,y)]
        assert sorted(vals)==([7,10] if c=='+' else [8,11])
        count+=1
    assert count==comb(h**g,2)
    return dict(sign=c,n=k+d,k=k,d=d,r=g,h=h,words=len(A),conflicts=count)

def indices(c,k,d,g):
    Q=[query(c,k,d,i,((0,1),)*g) for i in range(g)]
    count=0
    for t in product((0,1),repeat=g):
        w=words(c,k,d,t)[0]
        for i,b in enumerate(t):
            z=decide(w,Q[i],c,d)
            # sign +, earlier variable is -, larger answer. sign - reverses.
            assert (z>=9)==(b==int(c=='-'))
            count+=1
    return count

def aug(c,k,d):
    m=(d-5)//7
    r=min(m//2,1+(k-1)//7)
    b=(m//r).bit_length()-1
    B=r<<b
    pad=d-5-7*B+k
    count=0
    for bits in product((0,1),repeat=r*b):
        mask=[False]*B
        for j in range(r):
            z=sum(t<<(b-v-1) for v,t in enumerate(bits[j*b:j*b+b]))
            mask[((r-1-j)<<b)+z]=True
        w,_=build(c,mask,pad)
        assert len(w)==k+d
        for j,t in enumerate(bits):
            cut=prefix_query(c,bits[:j],r,b)
            loc=set(range(k-len(cut)))|{p+pad for p in cut}
            z=decide(w,set(range(k+d))-loc,c,d)
            assert (z>=9)==(t==int(c=='+'))
            count+=1
    return dict(n=k+d,k=k,d=d,r=r,b=b,probes=count)

def short(c,k,d):
    assert d>=4
    a=d-3 if d>=5 else 2
    tail='-' if d>=5 else ''
    other='+' if c=='-' else '-'
    passed=0
    for i,j in combinations(range(k+2),2):
        S=set(range(a))|{a+i,a+j}
        if tail:S.add(k+d-1)
        z=[]
        for l in (i,j):
            w='+'*a+c*l+other+c*(k+1-l)+tail
            z.append(decide(w,S,c,d))
        assert sorted(z)==([8,11] if d>=5 else [12,15])
        passed+=1
    return passed

def audit():
    tables=[]
    for d in range(6):
        by=[sorted(set(play(u) for u in product('+-',repeat=d) if u.count('+')==j)) for j in range(d+1)]
        if d<=4:assert all(len({j>=9 for j in s})==1 for s in by)
        if d<=3:assert all(len(s)==1 for s in by)
        tables.append(by)
    pairs=[];idx=0;small=0;augmented=[]
    for c in '-+':
        for k,d,r in [(11,11,1),(17,16,1),(23,19,2),(26,25,3),(32,31,3)]:
            pairs.append(determin(c,k,d,r))
        for g in range(1,9):
            d=7*g+4
            idx+=indices(c,d+3,d,g)
        for d in range(4,12):small+=short(c,21,d)
        for k,d in [(1,19),(2,40),(8,34),(15,61),(17,79),(33,64),(89,89)]:
            augmented.append(dict(sign=c,**aug(c,k,d)))
    return dict(orderTablesByPlusCount=tables,cliques=pairs,
                binaryIndexProbes=idx,smallPairs=small,augmented=augmented)
if __name__=='__main__':
    z=audit()
    for k,v in z.items():print(k,v)
