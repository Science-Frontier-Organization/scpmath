"""B6. Reconstruction via the two sorted arrays; two moving-boundary lower
bounds with known signs and no neutral letters. Backward strings use time
zero at the END. Every probe is checked by a forward replay.
"""
import itertools,random,math
from fractions import Fraction as F
from blocks import Quad,ceildiv

def above(x,t,strict):
    return x>t if strict else x>=t
def play(d,e,w,x,t,strict):
    for u,v in zip(d,e):x=max(0,min(w,x+u+v))
    return int(above(x,t,strict))
def arrays(d,w,x,t,a,k,strict):
    # independent first/last search. d in chronological order.
    f=[];s=[]
    for q in range(k+1):
        R=t-q*a
        j=0;r=0
        for u in (*reversed(d),0):
            j+=1
            R-=u
            y=x if j==len(d)+1 else w
            if not above(y,R,strict):break
            if above(0 if j<=len(d) else x,R,strict):r=j
        else:j=len(d)+2
        f.append(j);s.append(r)
    assert f==sorted(f) and s==sorted(s)
    return f,s
def read(pair,e):
    f,s=pair;cum=[0]
    for c in reversed(e):cum.append(cum[-1]+c)
    cum.append(cum[-1])
    j=min([len(cum)]+[i for q,i in enumerate(f) if i<len(cum) and cum[i]<=q])
    return int(any(0<i<j and cum[i]>=q for q,i in enumerate(s)))

def vectors(n,k):
    if n==0:
        yield ()
    else:
        for c in range(k+1):
            for z in vectors(n-1,k-c):yield (c,)+z

def barriers():
    rng=random.Random(17038)
    count=instances=0;ex=None
    for strict in [False,True]:
        for n in range(1,7):
            for k in (1,2,4):
                for i in range(26):
                    w=rng.randrange(1,110)
                    a=rng.randrange(1,13)
                    x=rng.randrange(w+1)
                    t=rng.randrange(w)+(not strict)
                    d=[rng.randrange(-2*w-10,2*w+10) if i%3==0 else rng.randrange(-15,16) for _ in range(n)]
                    if i<7:
                        w*=10**18;t*=10**18
                        d=[v*10**18+rng.randrange(-3,4) for v in d]
                        a*=10**18;x*=10**18
                    if i in (7,8):
                        d=[F(v,i-1) for v in d];a=F(a,3)
                    sig=arrays(d,w,x,t,a,k,strict)
                    instances+=1
                    for u in vectors(n,k):
                        assert play(d,[a*y for y in u],w,x,t,strict)==read(sig,u)
                        count+=1
                    if (ex is None or ex['score']<len(set(sig[0]))+len(set(sig[1]))) and i>=9:
                        ex=dict(score=len(set(sig[0]))+len(set(sig[1])),strict=strict,
                                d=d,w=w,x=x,t=t,unit=a,k=k,F=sig[0],S=sig[1])
    return dict(instances=instances,probes=count,example=ex)

def orbit(a,b,w,t,strict):
    """Pull the threshold into the band and make an infinite active tape."""
    m=a+b;z=t;p=''
    while above(z,m,not strict): # closed test: z>m. Open test: z>=m.
        z-=a;p+='+'
    assert above(z,0,not strict) and not above(z,m,not strict)
    def more():
        nonlocal z
        while True:
            if above(z,a,not strict):
                z-=a;yield '+',z
            else:
                z+=b;yield '-',z
    return p,more()

def rawcheck(back,erased,a,b,w,t,strict,want,start):
    assert all(0<=i<len(back) and back[i]=='-' for i in erased)
    z=start
    for i in reversed(range(len(back))):
        if i not in erased:z=max(0,min(w,z+(a if back[i]=='+' else -b)))
    assert int(above(z,t,strict))==want,(back,sorted(erased),a,b,w,t,want,z,strict)
def select_h(a,b,w):
    h=ceildiv(w,b)+1;m=a+b;z=h*a
    while z>=m:z-=m
    while min(z,m-z)>=a/4:
        h+=1;z+=a
        if z>=m:z-=m
    return h
def insert(a,b,w,t,strict,groups=2,slots=4):
    # At most k, and exact k by padding. All histories share the same prefix
    # and all insertion slots come from the same public live rotation.
    p,it=orbit(a,b,w,t,strict);m=a+b;h=select_h(a,b,w)
    cells=[];loc={}
    for g in range(groups):
        row=[]
        for i in range(slots):
            seg='';probe=None
            for _ in range(2000):
                c,z=next(it);seg+=c
                if probe is None and len(seg)>h and c==seg[-h-1]=='-':
                    probe=len(seg)-1
                if probe is not None and above(b,z,strict):
                    row.append((seg,probe));break
            else:raise AssertionError('arc not hit')
        cells.append(row)
    k=1+(groups-1)*h
    trials=cases=0
    for X in itertools.product(range(slots),repeat=groups):
        s=p;idx=[]
        for g,j in enumerate(X):
            for i,(seg,probe) in enumerate(cells[g]):
                if i==j:idx.append(len(s));s+='-'*h
                s+=seg
        pos=len(p)
        for g,j in enumerate(X):
            for b0 in range(1,slots.bit_length()):
                r=slots>>b0
                v=((j//(2*r))*2+1)*r-1
                query=pos+sum(len(u) for u,_ in cells[g][:v])+cells[g][v][1]
                erased={query}.union(*(set(range(z,z+h)) for z in idx[:g]))
                assert len(erased)==1+g*h and len(erased)<=k
                for pad in [False,True]:
                    word=s+'-'*(k if pad else 0)
                    rem=erased|set(range(len(s),len(s)+k-len(erased))) if pad else erased
                    if pad:assert len(rem)==k
                    key=(pad,X[:g],g,b0,v)
                    assert loc.setdefault(key,rem)==rem
                    rawcheck(word,rem,a,b,w,t,strict,int(j>v),w if pad else 0)
                    trials+=1
            pos+=sum(len(u) for u,_ in cells[g])+h
        cases+=1
    return dict(wordLength=len(s),insertLength=h,k=k,inputs=cases,questions=trials)

def clique(a,b,w,t,strict,groups=3,h=4):
    p,it=orbit(a,b,w,t,strict)
    l=ceildiv(w,b)+1
    between=[]
    for _ in range(groups):
        z=''
        while not z.endswith('-+'):
            z+=next(it)[0]
            assert len(z)<2000
        between.append(z[:-2])
    d=len(p)+sum(map(len,between))+groups*2+l
    # Add extra legal filler to force k>d. Actual witness depends only
    # on the first disagreement, not on the extra filler.
    k0=groups*(h+l-1)-l
    k=max(k0,d+1);n=d+k
    def pack(X):
        word=p;J=[]
        for u,i in zip(between,X):
            word+=u+'-'
            J.append(len(word))
            word+='-'*i+'+'+'-'*(h-1-i+l)
        return word+'-'*(k-k0),J
    def decode(X,Y,j,bit=False):
        x,J=pack(X);y,K=pack(Y)
        assert len(x)==len(y)==n and J==K
        Q=set(range(n-(k-k0),n))
        for i,u in enumerate(J):
            if i<j:
                assert X[i]==Y[i]
                Q|=set(range(u,u+h+l))-{u+X[i]}
            else:
                R={0,1} if bit else {X[i],Y[i]}
                if len(R)<2:R.add((X[i]+1)%h)
                Q|=set(range(u-1,u+h+(l if i>j else 0)))-{u+v for v in R}
        assert len(Q)==k
        # X[j]<Y[j] leaves '+-' in backward order vs '-+'.
        rawcheck(x,Q,a,b,w,t,strict,int(X[j]<Y[j]),0)
        rawcheck(y,Q,a,b,w,t,strict,int(Y[j]<X[j]),w)
        return Q
    count=0;index=0;prior={}
    for X,Y in itertools.combinations(itertools.product(range(h),repeat=groups),2):
        j=next(i for i in range(groups) if X[i]!=Y[i])
        decode(X,Y,j)
        count+=1
    for X in itertools.product((0,1),repeat=groups):
        for j in range(groups):
            Y=tuple(x^(i==j) for i,x in enumerate(X))
            Q=decode(X,Y,j,True)
            assert prior.setdefault((j,X[:j]),Q)==Q
            index+=1
    return dict(n=n,d=d,k=k,pairs=count,augmented=index)

def narrow():
    cnt=0;words=0
    for a,b in [(1,1),(3,4),(4,3),(1,5)]:
        L=a+b-1
        for w in sorted({1,L}):
            for n in (5,7):
                for bits in itertools.product('+-',repeat=n):
                    words+=1
                    for u in range(1<<n):
                        if any(c=='+' and u>>i&1 for i,c in enumerate(bits)):continue
                        k=u.bit_count()
                        suffix=max(0,n-k-L)
                        keep={i for i,c in enumerate(bits) if i>=suffix and c=='+'}
                        keep=set(sorted(keep)[-L:])
                        kept=[i for i in range(n) if not (u>>i&1)][-L:]
                        assert all((i in keep)==(bits[i]=='+') for i in kept)
                        for z in [0,w]:
                            x=y=z
                            for i,c in enumerate(bits):
                                if not (u>>i&1):x=max(0,min(w,x+(a if c=='+' else -b)))
                            for i in kept:y=max(0,min(w,y+(a if i in keep else -b)))
                            assert x==y
                        cnt+=1
    return dict(words=words,queries=cnt)

def audit():
    records=[]
    for a,b in [(1,1),(1,5),(3,4),(4,3),(5,2),(7,5),(Quad(1),Quad(0,1)),(Quad(0,1),Quad(1))]:
        for w in (a+b,2*(a+b)+1):
            for strict,t in ((False,w),(False,a),(True,0),(True,min(a+b,w-1))):
                irr=isinstance(a,Quad)
                spec=dict(a=str(a),b=str(b),w=str(w),t=str(t),strict=strict)
                spec.update(insert=insert(a,b,w,t,strict),
                            large=clique(a,b,w,t,strict,groups=2 if irr else 3,h=3 if irr else 4))
                records.append(spec)
    return dict(wide=records,barriers=barriers(),narrow=narrow())
if __name__=='__main__':
    v=audit()
    for k in ['barriers','narrow']:print(v[k])
    for k in ['insert','large']:
        print(k,{j:sum(x[k][j] for x in v['wide']) for j in v['wide'][0][k]})
