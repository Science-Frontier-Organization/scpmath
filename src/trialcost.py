"""F6: compatible point completions at vertices and other points of
the perturbation simplex. Independent evidence checks and cost bounds.
"""
import math, random
from fractions import Fraction as F
from itertools import product
from zigzag import all_orders, paths, make, closure, distances, extremal
from poset import minimum

def quantities(t,r,G):
    """Coordinate order: s,t, then K_i,J_i. t = mass to move per cell."""
    assert len(t)==2*r+2 and sum(t)==G and G<=F(1,8)
    a=F(1,8)+t[0];b=F(1,8)+G-t[1]
    U=[F(1,2)+x for x in t[2::2]]
    L=[F(1,2)-x for x in t[3::2]]
    return a,b,U,L
def certificate(d,E,P,Q,t,G,good=1):
    r=len(P)-1
    a,b,U,L=quantities(t,r,G)
    x={};h={}
    def assign(i,v,y):
        assert x.setdefault(i,v)==v and h.setdefault(i,y)==y
    z=a
    for i,(u,j) in enumerate(zip(P[1:],Q[:-1])):
        y=L[i]-z
        assign(j,z,y);z+=U[i]-L[i]
        assign(u,z,y)
    assert z==b
    assign(P[0],a,h[Q[0]])
    assign(Q[-1],b,h[P[-1]])
    if d not in x:assign(d,F(1,4),F(1,2))
    H=closure(d,E)|{(d,i) for i in range(d+1)}
    # Extend the partial assignment by the largest required lower bound.
    for i in range(d):
        if i in x:continue
        R={v for v in x if (i,v) in H}
        assign(i,max([0]+[x[v] for v in R]),max([0]+[h[v] for v in R]))
    assert all(x[i]>=x[j]>=0 and h[i]>=h[j]>=0 for i,j in H)
    assert x[d]+h[d]<=good
    assert x[P[0]]==a and x[Q[-1]]==b
    assert all(x[u]+h[u]==U[i] and x[j]+h[j]==L[i] for i,(u,j) in enumerate(zip(P[1:],Q[:-1])))
    return x,h

def divergence(p,q):return p*math.log(p/q)+(1-p)*math.log((1-p)/(1-q))
def prices(cost,gap,alpha,known=()):
    m=len(cost)
    Z=sum(math.sqrt(v) for i,v in enumerate(cost) if i not in known)
    if not Z:return dict(known=list(known),Z=0,upper=0,lower=0,draws=[0]*m,
                         shift=None,exactDistinctLower=0)
    s=[0 if i in known else math.sqrt(v)*gap/Z for i,v in enumerate(cost)]
    n=[0 if i in known else math.ceil(2*Z*math.log(1/alpha)/(gap*gap*math.sqrt(v)))
       for i,v in enumerate(cost)]
    assert sum(1/k for k in n if k)<=gap*gap/(2*math.log(1/alpha))+1e-15
    h=[1/8,1/8+gap]+[1/2]*(m-2)
    v=[x+y*(-1 if i%2 else 1) for i,(x,y) in enumerate(zip(h,s))]
    assert abs(sum(x*(-1 if i%2 else 1) for i,x in enumerate(v)))<1e-10
    assert all(divergence(x,y)<=10*t*t+1e-14 for x,y,t in zip(h,v,s))
    lb=Z*Z*divergence(1-alpha,alpha)/(10*gap**2)
    ub=sum(x*y for x,y in zip(n,cost))
    assert ub>=lb
    return dict(known=list(known),Z=Z,upper=int(ub),lower=lb,draws=n,shift=s,
                exactDistinctLower=(m-len(known))*(1-2*alpha))
def check_grid(d,E,P,Q):
    r=len(P)-1;L=2*r+2;g=F(1,8)
    # hard point table, all other cells unknown
    box,cells,n=make(d,P,Q)
    for i,c,h in cells:box[i][1-h][c]=box[i][h][c]
    eta=F(1,r+1)
    assert distances(box,E,n,eta)
    assert not distances(box,E,n,eta/2)
    if d<=4:assert minimum(box,E,n)[0]==eta
    for j in range(L):
        v=[0]*L;v[j]=g
        certificate(d,E,P,Q,v,g)
        i,c,h=cells[j]
        old=box[i][h][c]
        assert h==(j%2==0)
        box[i][h][c]=box[i][1-h][c]=old+(1 if h else -1)
        assert distances(box,E,n,F(0))
        box[i][h][c]=box[i][1-h][c]=old
    z=[0,g/(r+1)]*(r+1)
    certificate(d,E,P,Q,z,g,1-g/(r+1))
    certificate(d,E,P,Q,[g/L]*L,g)
    return L

def audit():
    samples=paths_checked=moved=0
    for d in range(1,5):
        for E in all_orders(d):
            for P,Q in paths(d,E):
                moved+=check_grid(d,E,P,Q);paths_checked+=1
    # Further, irregular sharing over as many as 40 arms.
    rng=random.Random(19103)
    for r in range(1,20):
        d,E,P,Q=extremal(r)
        for _ in range(55):
            m=2*r+2
            v=[rng.randrange(0,19) for j in range(m)];v[0]+=1
            g=F(1,rng.randrange(8,58))
            certificate(d,E,P,Q,[x*g/sum(v) for x in v],g)
            samples+=1
    scenarios=[]
    for c in [[1]*4,[1,4,9,16,25,36],[1,4,100,1,4,100,1,1]]:
        B=tuple(sorted(range(len(c)),key=lambda k:-c[k])[:2])
        cases=[prices(c,1/8,.05,K) for K in ((),B,tuple(range(len(c))))]
        scenarios.append(dict(cost=c,alpha=.05,gap=1/8,cases=cases))
    other=0
    for _ in range(560):
        m=2*rng.randrange(2,10)
        c=[rng.randrange(1,80) for i in range(m)]
        K=tuple(i for i in range(m) if rng.randrange(3)==0)
        prices(c,1/rng.randrange(8,60),1/rng.randrange(5,100),K)
        other+=1
    return dict(inducedPaths=paths_checked,singleCellRepairs=moved,randomSimplex=samples,
                randomCosts=other,scenarios=scenarios)
if __name__=='__main__':print(audit())
