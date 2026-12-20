"""E9. Initial orientation, uniform switch budgets, and ex-ante vs conditional cost."""
from fractions import Fraction as Q
from math import log2,ceil
from noisy import params,walk,test,bellman
from random import Random
from functools import lru_cache
bound=lru_cache(None)(bellman)
from adaptive import Model
from layers import Support

def heights(L,j):
    h=[0,L]
    for _ in range(2,j+1):h.append(max(1,log2(h[-1])))
    return h

def orient(L,j,p,default):
    h=heights(L,j)
    ts=[None,None]
    for i in range(2,j+1):
        x=h[i]
        if i==j:
            if default:x-=log2(1+(2*float(p)-1)*x)
            x+=2
        ts.append(max(2,ceil(x)))
    return ts

def evaluate(m,L,j,p):
    _,_,a=test(m,j,L,orient(L,j,p,True))
    _,_,b=test(m,j,L,orient(L,j,p,False))
    values=[]
    for rv,alt in zip(a,b[::-1]):
        r=tuple(p*x+(1-p)*y for x,y in zip(rv,alt))
        assert r[0]<=Q(1,2**L) and r[3]<=2
        values.append(r)
    t=max(v[1]+v[3] for v in values)
    return t,max(v[2] for v in values),max(v[3] for v in values),a,b

def equalized(m,L,j,p):
    # Weights relative to the two hypotheses. The Bellman relaxation charges
    # all arms equally. Flip prior when orientation changes. Each value >0.
    w=[(1,4),(1,2),(1,1),(2,1),(4,1)]
    b=[]
    for wt in w:
        z=bound(m,j,L,wt,iters=80+L*3)
        assert z>0 # clipping at zero did not affect the two branch values
        b.append(z)
    return max(p*u+(1-p)*v for u,v in zip(b,b[::-1]))

def support_checks():
    r=Random(87126);count=0;d={}
    for n in (1,2,3,4):
        for m in (2,3,4):
            for _ in range(18):
                M=[]
                for i in range(n):
                    A=[]
                    for _ in range(2):
                        v=tuple(r.randrange(1,7) for _ in range(m))
                        A.append([(r.randrange(n),v),(r.randrange(n),tuple(7-x for x in v))])
                    M.append(A)
                T=[[r.randrange(1,2**m) for _ in range(m)] for _ in range(n)]
                levels=Support(Model(m,7,M,T)).classify()
                for k in levels.values():
                    assert k in ('bounded','floor','almost',1)
                    count+=1;d[str(k)]=d.get(str(k),0)+1
    return count,d

def audit():
    points,kinds=support_checks()
    checks=0;rows=[]
    for L in (8,24,48):
        for m in (3,16):
            for j in (1,2,3,6,12,32):
                for p in (Q(1,2),Q(9,16),Q(3,4),Q(15,16),Q(1)):
                    n,r,sw,a,b=evaluate(m,L,j,p)
                    lo=equalized(m,L,j,p) if j in (1,2,3) else None
                    assert lo is None or lo<=n
                    checks+=1
                    if p==Q(1,2):
                        assert a==b and n==sum(x[1]+x[3] for x in a)/2
                    def fmt(x):return round(float(x),7)
                    h=heights(L,j)[-1]
                    _,_,K,B=params(m)
                    k=float(p)*(h-(log2(1+(2*float(p)-1)*h) if j>=2 else 0))
                    rows.append(dict(L=L,j=j,m=m,p=str(p),
                             lower=fmt(lo) if lo is not None else None,achieved=fmt(n),
                             asymptotic_without_O1=fmt(L/K+(1/B-1/K)*k),
                             worst_adverse=fmt(r),worst_switches=fmt(sw),
                             default_cut=orient(L,j,p,True)[-1],
                             conditional_max_cost=fmt(max(x[1]+x[3] for group in
                                  ([a,b] if p<1 else [a]) for x in group))))
    bound.cache_clear();walk.cache_clear()
    return dict(support_cases=points,kinds=kinds,total=checks,rows=rows,
                with_bounds=sum(z['lower'] is not None for z in rows),
                maximal_mean_switch_count=max(z['worst_switches'] for z in rows))
if __name__=='__main__':
    d=audit();print({k:v for k,v in d.items() if k!='rows'})
