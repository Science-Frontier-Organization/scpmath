"""Separation after known words, by integer matrix calculations."""
from erasure import P,Q,morph,law
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

@lru_cache(None)
def rows(s,a,b):
    return tuple(morph(tuple(int(i==j) for j in range(17)),s,a,b) for i in range(17))

def osc(v):
    return max(v)-min(v)

def mean_gap(s,a,b):
    x,y=rows(s+P,a,b),rows(s+Q,a,b)
    gap=[sum(i*(t[i]-u[i]) for i in range(17)) for u,t in zip(x,y)]
    return F(min(gap),(a+b)**(len(s)+7))

def contraction(k,a,b):
    vals=[]
    for z in product((P,Q),repeat=k):
        V=rows(''.join(z),a,b)
        vals.append(max(sum(abs(x-y) for x,y in zip(u,v)) for i,u in enumerate(V) for v in V[:i]))
    return F(max(vals),2*(a+b)**(7*k))

def bound(a,b):
    gap=min(mean_gap(P,a,b),mean_gap(Q,a,b))
    assert gap>=F(3*a**8*b**6,(a+b)**14)>0
    # Witness: previous block has four + pass and three - omitted,
    # current first three pass + only, pass the swap and miss both tail signs.
    best=None
    for k in range(4,0,-1):
        d=contraction(k,a,b)
        assert 0<=d<1
        lo=0
        j=1 if best is None else (best[0]-1)//k
        if best is not None and 32*d**j>gap:continue
        while 32*d**j>gap:j*=2
        while j-lo>1:
            mid=(j+lo)//2
            if 32*d**mid<=gap:j=mid
            else:lo=mid
        assert 32*d**j<=gap<32*d**(j-1)
        if best is None or k*j+1<best[0]:
            best=(k*j+1,k,d,j)
    D,k,d,j=best
    return dict(p=str(F(a,a+b)),minExpectedGap=str(gap),spacing=D,
         group=k,Dobrushin=str(d),groups=j)

def audit():
    tests=[bound(a,b) for a,b in [(1,1),(1,2),(1,4),(1,9),(2,3),(3,1)]]
    return dict(rows=tests,method='max row TV over 1..4 block words with integer counts')
if __name__=='__main__':print(audit())
