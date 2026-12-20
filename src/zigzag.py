"""F5. A one-variable test, and sharp induced-path obstruction sizes for
any given poset. This finite check is separate from the F4 cycle search.
"""
from itertools import combinations,product
from fractions import Fraction as F
from random import Random
from poset import minimum,mix_box

def closure(d,E):
    P={(i,i) for i in range(d)}|set(E)
    for k in range(d):
        P.update((i,j) for i in range(d) for j in range(d)
                 if (i,k) in P and (k,j) in P)
    return P

def distances(box,E,n,eta):
    """Return greatest feasible A, corresponding smallest B, or None."""
    p=eta.numerator;q=eta.denominator
    d=len(box);m=d+1;P=closure(d,E)|{(d,i) for i in range(m)}
    la=[q*lo[0]-p for lo,hi in box]+[max(q*lo[2]-p for lo,hi in box)]
    ua=[q*hi[0] for lo,hi in box]+[min(q*hi[2] for lo,hi in box)]
    lt=[q*lo[1]-p for lo,hi in box]+[max(q*lo[3]-p for lo,hi in box)]
    ut=[q*hi[1] for lo,hi in box]+[min(q*n-p,min(q*hi[3] for lo,hi in box))]
    x=list(map(min,ua,ut))
    if any(ut[i]<lt[j] for i,j in P):return
    # A shortest path can be taken simple. Nonnegative costs.
    for _ in range(m):
        for i,j in sorted(P):
            x[j]=min(x[j],x[i])
            x[i]=min(x[i],x[j]+ut[i]-lt[j])
    if any(x[i]<la[i] for i in range(m)):return
    b=[max(0,max(lt[j]-x[j] for j in range(m) if (i,j) in P)) for i in range(m)]
    assert all(0<=x[i]<=ua[i] and lt[i]<=x[i]+b[i]<=ut[i] for i in range(m))
    assert all(x[i]>=x[j] and b[i]>=b[j] for i,j in P)
    return x,b

def paths(d,E):
    """Induced paths L0,R1,L1,...,Lr,R(r+1) in the incidence graph."""
    P=closure(d,E)|{(d,i) for i in range(d+1)}
    def rec(L,R):
        i=L[-1]
        for j in range(d+1):
            if (i,j) not in P or j in R or any((t,j) in P for t in L[:-1]):continue
            B=R+(j,)
            if len(L)>1:yield L,B
            for k in range(d+1):
                if (k,j) in P and k not in L and not any((k,t) in P for t in R):
                    yield from rec(L+(k,),B)
    for i in range(d+1):yield from rec((i,),())

def support(L,R,d):
    # Each endpoint uses an A cell, inner roles use total cells.
    # The artificial node, when present, can draw each bound from a separate row.
    return min(d,len(set(L+R)-{d})+(L+R).count(d))
def stats(d,E):
    P=closure(d,E)
    w=max(k for k in range(1,d+1) if any(
          not any((i,j) in P or (j,i) in P for i,j in combinations(t,2))
          for t in combinations(range(d),k)))
    z=list(paths(d,E));r=max([0]+[len(L)-1 for L,R in z])
    m=max([min(2,d)]+[support(L,R,d) for L,R in z])
    assert r<=w and m<=2*w+2
    return dict(doses=d,width=w,maxReverse=r,helly=m,paths=len(z))

def make(d,L,R,strict=False):
    """Only two A cells and 2r total cells. Units are 1/n."""
    r=len(L)-1;n=8*(r+1) if strict else 8
    assert d not in L[:1]+R[:-1] and (d not in L+R or r==1)
    spare=iter([v for v in range(d) if v not in L+R])
    box=[([0]*4,[n]*4) for _ in range(d)]
    cells=[]
    def set_cell(i,c,h,x):
        if i==d:i=next(spare,0);c+=2
        box[i][h][c]=x;cells.append((i,c,h))
    set_cell(L[0],0,1,n//8)
    set_cell(R[-1],0,0,n//4)
    for i,j in zip(L[1:],R[:-1]):
        set_cell(i,1,1,n//2)
        set_cell(j,1,0,n//2-int(strict))
    assert len({(i,c) for i,c,_ in cells})==2*r+2
    assert len({i for i,_,_ in cells})==support(L,R,d)
    return box,cells,n

def extremal(w):
    # k_i=i, j_i=w+i, s=2w, t=2w+1.
    d=2*w+2;s,t=d-2,d-1
    E=[(i,w+i) for i in range(w)]+[(i,w+i+1) for i in range(w-1)]
    E.extend([(0,s),(s,w),(w-1,t),(t,2*w-1)])
    if w==1:E.append((t,s))
    return d,E,(s,)+tuple(range(w)),tuple(range(w,2*w))+(t,)

def verify(d,E,L,R,strict=False,independent=False):
    r=len(L)-1;box,cells,n=make(d,L,R,strict)
    v=F(1,r+1)
    assert distances(box,E,n,v)
    assert distances(box,E,n,v/2) is None
    if independent:assert minimum(box,E,n)[0]==v
    for i,c,h in cells:
        was=box[i][h][c];box[i][h][c]=n*h
        assert distances(box,E,n,F(0))
        box[i][h][c]=was
    return len(cells)
def all_orders(d):
    z=set();C=list(combinations(range(d),2))
    for m in range(2**len(C)):
        E=frozenset(closure(d,{p for i,p in enumerate(C) if m>>i&1}))
        if E not in z:yield E
        z.add(E)

def audit():
    rng=Random(9167)
    totalP=allpaths=deletes=0;summary=[]
    for d in range(1,6):
        p=a=c=0
        for E in all_orders(d):
            p+=1;s=stats(d,E)
            for L,R in paths(d,E):
                c+=verify(d,E,L,R,independent=d<=4)
                a+=1
        totalP+=p;allpaths+=a;deletes+=c
        summary.append(dict(d=d,orders=p,paths=a,deletedCells=c))
    family=[]
    for w in range(1,13):
        d,E,L,R=extremal(w)
        assert (L,R) in paths(d,E)
        # w disjoint chains cover the set; {k_i} is an antichain.
        for strict in [True,False]:
            assert verify(d,E,L,R,strict,True)==2*w+2
        family.append(dict(width=w,doses=d,denominatorMultiplier=w+1,
                           eta='1/'+str(8*(w+1)),left=L,right=R))
    cnt=0;tested=0;nonzero=0;witness=0
    for d in range(1,10):
        for _ in range(80):
            E=[(i,j) for i,j in combinations(range(d),2) if rng.randrange(3)==0]
            n=rng.randrange(3,20)
            box=mix_box(d,n,rng)
            s=stats(d,E);cnt+=1
            v,y,z=minimum(box,E,n)
            assert v.denominator<=s['maxReverse']+1
            nonzero+=bool(v)
            for t in set([v,v/2,min(n,v+1),F(0),F(n),F(rng.randrange(n*4+1),4)]):
                p=distances(box,E,n,t)
                assert bool(p)==(t>=v);tested+=1
            if v and d<=6:
                # determine the smallest actual support by dropping boxes.
                for k in range(1,s['helly']+1):
                    if any(minimum([box[i] if i in group else ([0]*4,[n]*4)
                            for i in range(d)],E,n)[0]==v
                           for group in combinations(range(d),k)):
                        break
                else:raise AssertionError('no witness of prescribed size')
                witness+=1
    return dict(orders=totalP,paths=allpaths,removed=deletes,bySize=summary,
        randomOrders=cnt,thresholdChecks=tested,positive=nonzero,
        subsetTests=witness,sharpFamily=family)
if __name__=='__main__':print(audit())
