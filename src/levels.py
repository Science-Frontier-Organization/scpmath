"""C9. Dynamic capacity, exhaustive small trees, constructive INDEX tests.
A leaf has a length and a private prefix of zeros; all remaining bits are 1.
Tuples represent the ordered children. Locations here are zero based.
"""
from functools import lru_cache
from itertools import combinations,product
from math import prod
from random import Random

@lru_cache(None)
def cap(r,d):
    if d<1:return 0
    if r==0:return 1
    return max(t*cap(r-1,d+1-t) for t in range(1,d+1))
def formula(r,d):
    if d<1:return 0
    if r==0:return 1
    a,b=divmod(r+d-1,r)
    return a**(r-b)*(a+1)**b
def public_count(r,n,d):
    k=min(n,formula(r,d))
    if k==0:return 1
    a,b=divmod(n,k)
    return (a+1)**(k-b)*(a+2)**b

def atoms(t):
    return [t] if isinstance(t,int) else [q for z in t for q in atoms(z)]
def shape(r,n,d):
    """Breadth r, maximum k. Delete surplus rightmost leaves."""
    assert r>=1 and n>=1 and d>=1
    q,j=divmod(d+r-1,r);arities=[q+1]*j+[q]*(r-j)
    k=min(n,formula(r,d));a,b=divmod(n,k)
    def rec(level,offset):
        if level==r:return a+(offset<b)
        mul=prod(arities[level+1:])
        return tuple(rec(level+1,offset+i*mul) for i in range(arities[level])
                     if offset+i*mul<k)
    return rec(0,0)

def versions(t,v=0,w=(),level=1):
    if isinstance(t,int):yield (v,t,w);return
    p=v;starts=[]
    for h in t:starts.append(p);p+=sum(atoms(h))
    for j,h in enumerate(t):
        yield from versions(h,starts[j],w+tuple((u,level) for i,u in enumerate(starts) if i!=j),level+1)

def probe(n,where,others):
    z=['.']*n
    assert len(set([where]+[i for i,e in others]))==len(others)+1
    z[where]='?'
    for u,e in others:z[u]=e
    return tuple(z)

def serial(t,x):
    # Convolution: r start bits and one private letter per column.
    if not isinstance(t,int):
        out=[]
        for child in t:
            seg=serial(child,x);out+= [((i==0,)+shape,bit) for i,(shape,bit) in enumerate(seg)]
        return out
    b=next(x)
    assert 0<=b<=t
    return [((),int(i>=b)) for i in range(t)]

def finite(history,query):
    # All internal sibling markers are labelled by their depth (1..r).
    # The first unmarked child is the chosen one. A second one is impossible.
    r=len(history[0][0]);inside=[False]*r;answer=None;old=0
    for j,((flags,bit),q) in enumerate(zip(history,query,strict=True)):
        if not j and not all(flags):return None
        if tuple(flags)!=tuple(sorted(flags)):return None
        if flags and flags[-1]:old=0
        if old>bit:return None
        old=bit;path=True;ok=(q in ('.','?'))
        for e,start in enumerate(flags):
            if not path:inside[e]=False
            elif start:
                if inside[e] and answer is None:return None
                if q==e+1:inside[e]=False;ok=True
                elif answer is not None:return None
                else:inside[e]=True
            path=path and inside[e]
        if not ok:return None
        if q=='?':
            if not path or answer is not None:return None
            answer=bit
    return answer

@lru_cache(None)
def allshapes(n,r):
    if not r:return (n,)
    out=[]
    for i in range(n):
        for p in combinations(range(1,n),i):
            z=(0,)+p+(n,)
            out+=list(product(*(allshapes(b-a,r-1) for a,b in zip(z,z[1:]))))
    return tuple(out)
def fixed(t,x,d):
    return [(s,s+l,s+k) for (s,l,w),k in zip(versions(t),x) if len(w)<d]
def read(archive,q):
    i=q.index('?')
    return next(int(i>=z) for a,b,z in archive if a<=i<b)

def audit():
    basic=0;counts=traces=queries=samples=0
    for r in range(1,14):
        for d in range(110):
            assert cap(r,d)==formula(r,d);basic+=1
    for r,high in ((1,7),(2,6),(3,5),(4,4)):
        for n in range(1,high+1):
            for d in range(n+2):
                k=0
                for t in allshapes(n,r):
                    p=prod(l+1 for s,l,w in versions(t) if len(w)<d)
                    k=max(k,p);counts+=1
                assert k==public_count(r,n,d)
                if d:
                    u=shape(r,n,d)
                    assert k==prod(l+1 for s,l,w in versions(u) if len(w)<d)
    for r in (1,2,3):
        n=4
        for t in allshapes(n,r):
            x=[i//2 for i in atoms(t)];hist=serial(t,iter(x))
            legal={probe(n,s+i,w):int(i>=y) for (s,l,w),y in zip(versions(t),x) for i in range(l)}
            assert len(legal)==n
            for z in product(('.','?')+tuple(range(1,r+1)),repeat=n):
                assert finite(hist,z)==legal.get(z),(hist,z,finite(hist,z),legal.get(z))
                traces+=1
    # Independent binary choices, with higher bits to the left supplied to Bob.
    rng=Random(1770);rows=[]
    for n in (16,37,129,256):
        for r in (1,2,3,4):
            for d in (1,3,5,9,15,26):
                t=shape(r,n,d);v=list(versions(t));k=min(n,formula(r,d))
                assert len(v)==k
                widths=[(l+1).bit_length()-1 for s,l,w in v]
                x=[rng.randrange(1<<h) for h in widths];h=serial(t,iter(x))
                storage=fixed(t,x,d);assert len(storage)==k
                for (s,l,w),z,j in zip(v,widths,x):
                    assert len(w)<d
                    for i in range(z-1,-1,-1):
                        upper=j>>(i+1)
                        q=probe(n,s+(upper<<(i+1))+(1<<i)-1,w)
                        assert 1-finite(h,q)==1-read(storage,q)==(j>>i)&1
                        queries+=1
                samples+=1
                if n==256:rows.append([n,r,d,k,(public_count(r,n,d)-1).bit_length(),sum(widths)])
    return dict(capacity=basic,shapeChecks=counts,convolutions=traces,INDEXcases=samples,
                bitQueries=queries,n_r_d_leaves_publicBits_codeBits=rows)
if __name__=='__main__':print(audit())
