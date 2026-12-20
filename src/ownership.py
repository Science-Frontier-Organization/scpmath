"""F20. Exact arithmetic. Compare a public-skeleton archive and adaptive
free lookups with uncompressed profiles. Tests never read hidden entries
in the decoder, except through the explicitly counted paid calls.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from opportunity import tables,canonical,eta

def skeleton(p,q,r):
    """Inputs p,q have PUBLIC S,F only. r is max allowed cumulative change."""
    n=len(p)
    v=[sum(a[i+1][0]-a[i][0] for a in (p,q)) for i in range(n-1)]
    a=[0];b=[];t=0
    for i,z in enumerate(v):
        assert z>=0
        if t+z>r:
            b.append(t+z);a.append(i+1);t=0
        else:t+=z
    b.append(1)
    assert sum(b)<=3 and len(b)==len(a)
    return a,b

def rounded(y,g):
    return (y/g+Q(1,2))//1
def ceil(y):return -((-y)//1)
def fmt(a):return [str(x) for x in a]
def public(p):return [r[:2] for r in p]
def plan(p,q,h,e,N=0):
    if N:
        assert e==0
        ids=list(range(len(p)))
        V=[sum(a[i+1][0]-a[i][0] for a in (p,q)) for i in ids[:-1]]+[1]
        unit=Q(1,N)
    else:
        ids,V=skeleton(p,q,e/4)
        unit=e/2
    width=[ceil(t/unit) for t in V]
    saved=set(sorted(range(len(ids)),key=width.__getitem__)[:max(0,len(ids)-h)])
    return ids,width,saved,unit

def encode(plan,d):
    ids,width,saved,unit=plan
    z=[rounded(d[i],unit) for i in ids]+[0]
    word=0;bits=0
    for t in sorted(saved):
        k=z[t]-z[t+1]+width[t]
        assert 0<=k<=2*width[t]
        w=(2*width[t]).bit_length()
        word=(word<<w)+k;bits+=w
    assert word.bit_length()<=bits
    return word,bits
def decode(plan,word,n,audit):
    ids,width,saved,unit=plan
    x=[None]*n;nextval=0;stop=n
    for j in reversed(range(len(ids))):
        if j in saved:
            w=(2*width[j]).bit_length()
            v=nextval+(word&((1<<w)-1))-width[j];word>>=w
        else:
            v=rounded(audit(ids[j]),unit)
        x[ids[j]:stop]=[v*unit]*(stop-ids[j])
        nextval=v;stop=ids[j]
    assert not word and None not in x
    return x

def real(P,N):return tuple(tuple(Q(i,N) for i in z) for z in P)
def family(n,m,x):
    p=[];q=[]
    for i in range(n):
        r=i*m//n+1
        s=Q(1,8)+Q(r,8*m);f=Q(1,8);c=Q(1,4)+Q(m-r,16*m)
        p.append((s,f,c+x[r-1]));q.append((s,f,c))
    return p,q
def legal(p):
    for i,(s,f,c) in enumerate(p):
        assert min(s,f,c,1-s-f-c)>=0
        if i:
            x,y,z=p[i-1]
            assert f>=y and z>=c and s-x>=z-c

def law(p,q,e,h,N=0,subsets=None):
    n=len(p)
    d=[z-w for (*_,z),(*_,w) in zip(p,q)]
    policy=plan(public(p),public(q),h,e,N)
    word,bits=encode(policy,d)
    paid=[]
    def read(i):
        paid.append(i);return d[i]
    unpack=decode(policy,word,n,read)
    assert len(paid)<=h and max(abs(a-b) for a,b in zip(d,unpack))<=e/2
    for J in subsets or [range(n)]:
        exact=eta([p[i] for i in J],[q[i] for i in J])
        approx=eta([p[i][:2]+(unpack[i],) for i in J],[q[i][:2]+(0,) for i in J])
        assert abs(exact-approx)<=e
    return [len(policy[0]),len(paid),bits]
def menus(n):
    return [tuple(i for i,z in enumerate(k) if z)
             for k in product((False,True),repeat=n) if any(k)]

def audit():
    rng=Random(2027009)
    tests=checks=cases=free=0;compressed=0
    for n in (1,2,4,6,9,35,100,180):
        for _ in range(32):
            N=rng.randrange(2*n+1,10*n+100)
            p,q=[real(tables([(rng.randrange(n+1),rng.randrange(3)) for j in range(N)],n),N)
                 for _ in (0,1)]
            subsets=menus(n) if n<=6 else [range(n),sorted(rng.sample(range(n),7))]
            for e in (Q(0),Q(1,1009),Q(1,128),Q(1,29),Q(1,4)):
                x=law(p,q,e,rng.randrange(n+1),N if not e else 0,subsets)
                tests+=1;checks+=len(subsets);compressed+=int(x[0]<n);free+=int(x[2]==0)
    # Fully separated families, integer counts and rational approximation.
    for n in range(1,5):
        N=4*n-2;s=N//(2*n-1)
        for x in product(range(s+1),repeat=n):
            q=[(2*i*s,0,(n-1-i)*s) for i in range(n)]
            p=[(a,b,c+j) for (a,b,c),j in zip(q,x)]
            for v in (p,q):assert canonical(v,N) is not None
            for J in menus(n):
                assert eta([p[i] for i in J],[q[i] for i in J])==max(x[i] for i in J)
                cases+=1
    approx=0
    for n,m in ((1,1),(2,2),(5,3),(6,4)):
        e=Q(1,128*m)
        for xs in product((0,3*e,6*e),repeat=m):
            p,q=family(n,m,xs);legal(p);legal(q)
            for J in menus(n):
                assert eta([p[i] for i in J],[q[i] for i in J])==max(xs[i*m//n] for i in J)
                approx+=1
    # Length can be much larger than the number of public representatives.
    # Interpolate smooth monotone paths on the same public S,F observations.
    n=16384;rv=[Q(i%3,32*n) for i in range(n)]
    p,q=family(n,n,rv);legal(p);legal(q)
    detail=[]
    for den in (128,512,2048):
        for h in (0,100,n):
            detail.append(dict(n=n,den=den,budget=h,
                   representatives_audits_bits=law(p,q,Q(1,den),h)))
    return dict(reconstructions=tests,menus=checks,compressed=compressed,
        zeroBits=free,finiteLowerChecks=cases,approxLowerChecks=approx,example=detail)
if __name__=='__main__':print(audit())
