"""B8. Exact count of reachable clipped translations, including constants.
Three independent methods for finite examples: full value vectors on the
grid, reachability in prefix-height graphs, and a two-letter formula.
For irrational examples compare exact Q(sqrt(2)) triples with circular gaps.
"""
from math import gcd,ceil
from itertools import product
from fractions import Fraction as Q
from collections import deque
from blocks import Quad,ceildiv

def clip(x,w):
    return max(0,min(w,x))

def vectors(w,D):
    # Slow black box, no formula about extrema, uses every integer input.
    u=tuple(range(w+1))
    dist={u:0}
    q=deque([u])
    while q:
        x=q.popleft()
        for d in D:
            y=tuple(clip(t+d,w) for t in x)
            if y not in dist:
                dist[y]=dist[x]+1;q.append(y)
    return dist

def positions(w,D):
    todo=[0,w];got=set(todo)
    while todo:
        x=todo.pop()
        for d in D:
            y=clip(x+d,w)
            if y not in got:
                got.add(y);todo.append(y)
    return got

def connections(h,D):
    # Reachable endpoints of walks in the graph, with no clipping.
    R=[]
    for i in range(h+1):
        p=[i];t={i}
        while p:
            x=p.pop()
            for d in D:
                y=x+d
                if 0<=y<=h and y not in t:t.add(y);p.append(y)
        R.append(t)
    return {(v,y) for v in range(h+1) for y in range(h+1)
            if (0 in R[v] and h in R[0] and y in R[h]) or
               (h in R[v] and 0 in R[h] and y in R[0])}

def formula(h,a,b):
    m=a+b
    assert gcd(a,b)==1
    if h>=m-1:return (h+1)**2
    start=next(i for i in range(m) if (a*i)%m>h)
    paths=[[]]
    for j in range(1,m):
        t=(start+j)*a%m
        if t<=h:paths[-1].append(t)
        else:paths.append([])
    for p in paths:
        if 0 in p and h in p:
            u,v=sorted([p.index(0),p.index(h)])
            return (u+1)*(len(p)-v)
    return 0

def reachable(w,D):
    assert min(D)<0<max(D)
    # For non-integral w the returned tuples represent continuous maps.
    maps={(0,x,x) for x in positions(w,D)}
    for h in range(ceil(w)):
        for v,y in connections(h,D):maps.add((y-v,y,y+w-h))
    return maps

def step(u,w,d):
    shift,lo,hi=u
    a=clip(lo+d,w);b=clip(hi+d,w)
    return (shift+d if a!=b else 0,a,b)
def by_triples(w,D):
    q=[(0,0,w)];got=set(q)
    while q:
        u=q.pop()
        for d in D:
            v=step(u,w,d)
            if v not in got:
                got.add(v);q.append(v)
    return got

def check_grid(w,D):
    maps=reachable(w,D)
    keys={tuple(y+max(0,min(z-y,x+s-y)) for x in range(w+1))
             for s,y,z in maps}
    dist=vectors(w,D)
    assert keys==dist.keys() and len(keys)==len(maps)
    fixed=[d for x,d in dist.items() if x[0]==x[-1]]
    return dict(width=w,steps=D,maps=len(maps),constants=len(fixed),
        shortestReset=min(fixed),diameter=max(dist.values()))

def circle(a,b,w,N):
    m=a+b
    R={0}
    gap=[m]
    see={(0,0,w)};level=set(see)
    data=[]
    for n in range(1,N+1):
        level={step(u,w,d) for u in level for d in (a,-b)}
        see.update(level)
        f=sum(u[1]<u[2] for u in level)
        c=len(level)-f
        v=n*a
        while v>=m:v-=m
        assert v not in R
        R.add(v)
        pts=sorted(R)+[m]
        gap=[s-r for r,s in zip(pts,pts[1:])]
        if w<=m:assert sum(g>m-w for g in gap)==f
        if w==m:
            p=ceildiv(w,a);q=ceildiv(w,b)
            assert f==n+1
            assert c==(n>=p)+(n>=q)+max(0,n-min(p,q))
        assert sum(u[1]<u[2] for u in see)==sum(t[1] for t in data)+f+1
        data.append([n,f,c,len(see)])
    return dict(width=str(w),n_nonconstant_constant_union=data)

def audit():
    pairs=multi=parts=0
    for a,b in product(range(1,9),repeat=2):
        if gcd(a,b)>1:continue
        for h in range(a+b+3):
            assert formula(h,a,b)==len(connections(h,(a,-b)))
            parts+=1
        for w in range(1,13):
            t=check_grid(w,(a,-b))
            assert t['maps']==t['constants']+sum(formula(h,a,b) for h in range(w))
            pairs+=1
    for a,b,c in product(range(1,5),repeat=3):
        D=(a,-b,-c)
        for w in (3,6,9):
            check_grid(w,D);multi+=1
    nonint=0
    for a,b,w in product(range(1,5),range(1,5),[Q(7,3),Q(13,2),Q(26,3)]):
        assert reachable(w,(a,-b))==by_triples(w,(a,-b));nonint+=1
    hlist=[formula(h,3,4) for h in range(16)]
    cases=[check_grid(16,D) for D in ((3,-4),(3,-4,-6),(3,-4,-5),(3,-4,1))]
    assert hlist[:6]==[1,0,0,1,4,4]
    assert reachable(16,(3,-4))==reachable(16,(3,-4,-6))
    assert cases[0]['maps']==cases[1]['maps']==1432
    a=Quad(0,1);b=Quad(1,0)
    return dict(binaryWidths=pairs,heightFormula=parts,multiple=multi,
        fractionalWidths=nonint,example=cases,byHeight=hlist,
        irrational=[circle(a,b,w,n) for w,n in
             ((Quad(2,0),32),(a+b-Q(1,24),45),(a+b,40),(a+b+Q(1,2),21))])
if __name__=='__main__':print(audit())
