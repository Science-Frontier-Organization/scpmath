"""Ordered obstacles on a partial order: difference constraints with exact
arithmetic, a cycle certificate, atom oracle and unbounded witness family.
Every input unit is 1/n. Edges ij mean i is weakly less restrictive than j.
"""
from fractions import Fraction as F
from itertools import combinations, product, combinations_with_replacement
from random import Random
from math import gcd
from dose import mix_box,twice_min,truth

def graph(box,order,n):
    d=len(box)
    S=2*d+2
    def X(i):return 2*i
    def Z(i):return 2*i+1
    E=[]
    # i -> j, x_j-x_i <= w + a * eta, and location
    def arc(i,j,w,a=0,why=''):
        E.append((i,j,w,a,why))
    def bounds(i,lo,hi,j):
        l,t=lo;u,v=hi
        arc(S,X(i),u,0,('x<=u',j))
        arc(X(i),S,-l,1,('x>=l-e',j))
        arc(Z(i),X(i),v,0,('T<=v',j))
        arc(X(i),Z(i),-t,1,('T>=t-e',j))
    for i in range(d+1):
        arc(X(i),S,0,0,('x>=0',i))
        arc(S,Z(i),0,0,('z<=0',i))
    arc(Z(d),X(d),n,-1,'mass')
    for i,(lo,hi) in enumerate(box):
        assert len(lo)==len(hi)==4 and all(0<=a<=b<=n for a,b in zip(lo,hi))
        bounds(i,lo[:2],hi[:2],i)
        bounds(d,lo[2:],hi[2:],i)
        arc(X(d),X(i),0,0,('x cap',i))
        arc(Z(i),Z(d),0,0,('z cap',i))
    for i,j in order:
        arc(X(i),X(j),0,0,('x order',i,j))
        arc(Z(j),Z(i),0,0,('z order',i,j))
    return S+1,E

def relax(g,p=0,q=1):
    # Bellman--Ford at eta = p / q in count units.
    n,E=g
    vals=[0]*n;pred=[None]*n
    for _ in range(n):
        last=None
        for e in E:
            i,j,w,a,_=e
            t=vals[i]+w*q+a*p
            if vals[j]>t:
                vals[j]=t;pred[j]=e;last=j
        if last is None:
            return [y-vals[-1] for y in vals],None
    for _ in range(n):last=pred[last][0]
    s=last;cycle=[]
    while True:
        arc=pred[last];cycle.append(arc);last=arc[0]
        if last==s:break
        assert len(cycle)<=n
    assert sum(e[2]*q+e[3]*p for e in cycle)<0
    return None,cycle[::-1]

def check(box,order,n,sol,p,q):
    X,Z=sol[:-1:2],sol[1:-1:2]
    c,r=X[-1],X[-1]-Z[-1]
    assert sol[-1]==0 and 0<=c<=r<=q*n-p
    for i,(lo,hi) in enumerate(box):
        assert 0<=X[i]<=c and Z[-1]<=Z[i]<=0
        m=(X[i],X[i]-Z[i],c,r)
        assert all(q*x-p<=y<=q*z for x,y,z in zip(lo,m,hi))
    assert all(X[i]>=X[j] and Z[i]<=Z[j] for i,j in order)

def minimum(box,order,n):
    # Each cycle ratio has positive denominator <= number of edges in
    # a simple cycle. Local units are counts. Two distinct such ratios
    # differ by >= 1/(#vertices)^2. Recover exact value from last cut.
    g=graph(box,order,n)
    sol,cyc=relax(g)
    if sol is not None:
        check(box,order,n,sol,0,1)
        return F(0),sol,[]
    q=g[0]**2+1
    lo,hi=0,n*q
    while hi-lo>1:
        mid=(lo+hi)//2
        if relax(g,mid,q)[0] is None:lo=mid
        else:hi=mid
    _,z=relax(g,lo,q)
    den=sum(e[3] for e in z)
    assert den>0
    eta=F(-sum(e[2] for e in z),den)
    assert lo<eta*q<=hi
    sol,_=relax(g,eta.numerator,eta.denominator)
    check(box,order,n,sol,eta.numerator,eta.denominator)
    return eta,sol,z

def atoms(d,edges,n):
    # independent coupling: a type is a downset of the input poset
    a=[(0,)*(4*d)]
    for good in product((0,1),repeat=d):
        if any(good[i]<good[j] for i,j in edges):continue
        for u in [0,1]:
            a.append(tuple(z for t in good for z in (t*(1-u),t,1-u,1)))
    if not n:return {(0,)*(4*d)}
    return {tuple(map(sum,zip(*xs))) for xs in combinations_with_replacement(a,n)}

def fence(k):
    n=8*k;d=2*k+1
    E=[(i if i%2==0 else i+1,i+1 if i%2==0 else i) for i in range(d-1)]
    box=[]
    for j in range(d):
        t=4*k-j%2
        a=3*k if j==0 else (k if j==d-1 else None)
        box.append(((a or 0,t,4*k,n),(n if a is None else a,t,4*k,n)))
    return box,E,n

def audit():
    rng=Random(472249);chains=0;cases=0;integral=0;cycles=0
    for d in range(1,9):
        for _ in range(100):
            E=[(i,i+1) for i in range(d-1)]
            n=100;box=mix_box(d,n,rng)
            val,_,z=minimum(box,E,n)
            assert val*2==twice_min(box,n)
            chains+=1
    for d in range(1,5):
        for _ in range(14):
            E=[(i,j) for i,j in combinations(range(d),2) if rng.randrange(2)]
            n=2
            tables=[atoms(d,E,i) for i in range(n+1)]
            for j in range(16):
                box=mix_box(d,n,rng)
                val,sol,z=minimum(box,E,n)
                for t in range(n+1):
                    assert truth(box,n,t,tables)==(t>=val)
                    integral+=1
                cases+=1;cycles+=bool(z)
    examples=[]
    for k in range(1,11):
        box,E,n=fence(k)
        eta,sol,wit=minimum(box,E,n)
        assert eta/n==F(1,8*(k+1))
        # The induced order after deleting a point. No transitive paths of length 2.
        d=len(box)
        for i in range(d):
            sub=box[:i]+box[i+1:]
            ed=[(x-(x>i),y-(y>i)) for x,y in E if i not in (x,y)]
            assert minimum(sub,ed,n)[0]==0
        examples.append(dict(k=k,doses=d,measurementDenominator=n,
           minContamination=str(eta/n),inInputUnits=str(eta),
           cycleSlope=sum(e[3] for e in wit),cycle=wit,allDeletionsCompatible=d,
           potentials=sol,solutionScale=n*eta.denominator))
    return dict(chainsCompared=chains,randomDAGBoxes=cases,negativeCycleCases=cycles,
        atomicIntegerChecks=integral,fences=examples)

if __name__=='__main__':
    r=audit();print({k:v for k,v in r.items() if k!='fences'})
    for v in r['fences']:print(v['k'],v['minContamination'],v['cycleSlope'])
