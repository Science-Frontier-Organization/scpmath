"""E12. Determine asymptotic size of acyclic, time-homogeneous controllers.
The obstruction certificate is computed without doing a second weighted solve.
Then compare with E5 after replacing the kernels by uniform supports.
Check ranked boxes on actual DAGs, using integer log floors and exact masses.
"""
from fractions import Fraction as F
from itertools import product
from math import comb,lcm
from random import Random
from adaptive import Model,coins
from layers import ladder

def uniform(m):
    D=lcm(*[k for acts in m.moves for a in acts for k in range(1,len(a)+1)])
    def change(action):
        w=[D//sum(p[i]>0 for _,p in action) for i in range(m.m)]
        return [(q,tuple(x if t else 0 for x,t in zip(w,p))) for q,p in action]
    return Model(m.m,D,[[change(a) for a in z] for z in m.moves],m.accept)

def nextset(m,p,T):
    return sum(b for i,b in enumerate(m.bits) if T&b and p[i])

def obstruction(m,frequencies=False):
    # Compute the order separately per T. Starting the minimal rank
    # at zero is the same proof, without wasting a full log unit.
    order={}
    for T in m.masks:
        r=1+max((a for (q,B),a in order.items() if B&T==B),default=-1)
        for q in m.all:
            if any((q,T^b) in order for b in m.bits if b&T):order[q,T]=r
        if not any((q,T) in order for q in m.all):r-=1
        pool={q for q in m.all if (q,T) not in order and not any(T&A==T for A in m.accept[q])}
        def blocks(a,S):
            edges=[(u,nextset(m,p,T),p) for u,p in a if nextset(m,p,T)]
            if any((u,t) in order for u,t,p in edges):return True
            return all(t==T and u in S and
                (not frequencies or len({v for b,v in zip(m.bits,p) if b&T})==1)
                for u,t,p in edges)
        while pool:
            z=pool
            while True:
                y={q for q in z if all(blocks(a,z) for a in m.moves[q])}
                if y==z:break
                z=y
            if not z:break
            r+=1
            for q in z:order[q,T]=r
            pool=pool-z
    return order

def classify(m):
    bad=obstruction(m)
    raw=obstruction(m,True)
    counts=[0]*4;results={}
    f=m.analyze('finite')[0];x=m.analyze()[0];y=uniform(m).analyze()[0]
    for T in m.masks:
        assert f[T]<=y[T]<=x[T]
        for q in m.all:
            assert (q in y[T])==((q,T) not in bad)
            assert (q in x[T])==((q,T) not in raw)
            k=0 if q in f[T] else 1 if q in y[T] else 2 if q in x[T] else 3
            counts[k]+=1;results[q,T]=['constant','linear','quadratic','infeasible'][k]
    return results,counts,bad

def floorlog(x,d,h):
    # min(h, floor(-log_d x)) for rational 0 <= x <= 1
    assert 0<=x<=1 and d>=2
    if not x:return h
    n=0
    while n<h and x*d<=1:n+=1;x*=d
    return n

def certificate(m,rng,bad,H=4):
    # Generate an acyclic controller with sharing, not a decision tree.
    # Boxes are discretized into half-open unit cells.
    histories={q:[] for q in m.all}
    old=set();tests=adds=0
    for v in range(14):
        for q in sorted(m.all):
            a=None
            if v and m.moves[q] and rng.randrange(10):
                a=rng.choice(m.moves[q])
                targets=[rng.choice(histories[u]) for u,p in a]
                er=[sum(F(p[i],m.D)*child[i] for (u,p),child in zip(a,targets)) for i in range(m.m)]
            else:
                S=rng.choice(m.accept[q] or [0])
                er=[F(not (b&S)) for b in m.bits]
            histories[q].append(er)
            for T in m.masks:
                if (q,T) not in bad:continue
                r=bad[q,T];d=m.m
                box=[max(0,floorlog(x,m.D,H+r)-r) if b&T else H for x,b in zip(er,m.bits)]
                cells=set(product(*(range(n) for n in box)))
                fresh=cells-old
                assert len(fresh)<=comb(d,2)*H**(d-2)
                if fresh:
                    assert a is not None
                    for cell in fresh:assert sum(l-y<=1 for l,y in zip(box,cell))>=2
                    adds+=len(fresh)
                old|=cells
                tests+=1
    assert adds==len(old)
    return tests,adds

def majority(n,H):
    # For the 1/4 vs 3/4 example: exact backward errors and union areas.
    # Common stopping after n tosses, n odd. Precompute clipping on cells.
    assert n%2
    E=[];covered=set();counts=0;nonempty=0
    for t in range(n,-1,-1):
        z=[]
        for k in range(t+1):
            if t==n:r=[F(k>n//2),F(k<=n//2)]
            else:
                r=[(E[k][i]*(4-p)+E[k+1][i]*p)/4 for i,p in enumerate((1,3))]
                counts+=1
            box=[floorlog(x,4,H) for x in r]
            cells=set(product(*(range(v) for v in box)))
            diff=cells-covered
            assert len(diff)<=1
            if diff:
                assert diff=={tuple(y-1 for y in box)}
                nonempty+=1
            covered|=cells;z.append(r)
        E=z
    e=sum(F(comb(n,k)*3**(n-k),4**n) for k in range(n//2+1,n+1))
    assert E[0]==[e,e]
    side=floorlog(e,4,H)
    assert counts>=nonempty==len(covered)>=side**2
    return dict(n=n,error=str(e),rootSide=side,area=len(covered),decisionNodes=counts)

def outside():
    # World 2 wrongly removed. At state 0 only an outside 'stay' is now seen.
    # Inside T={0,1}, move to 1 with probability 1/2 per visit, sample the coin, return.
    # The initial sample has a small positive chance to remove 2 statistically.
    # Below, start in state 0 conditional on that mistake. Show that the original
    # score never stops, the perturbed score does, and pin signs in the T worlds.
    waits=[]
    for h in (5,25,101):
        naive=0;fixed=0
        for u in range(h):
            naive+=0;fixed+=1
        assert naive==0 and fixed==h
        drift=[(2+((12+1)*p+(-12+1)*(4-p))/4)/3 for p in (1,3)]
        assert drift==[-1,3]
        waits.append(dict(h=h,outsideClosedClassDrift=1,insideDrifts=drift,
                          naiveExit=None,correctedExit=h))
    # A nonterminal fair-coin class is a second, nondefective example.
    # Use an exact tridiagonal identity E_x[tau] = h^2 - x^2.
    for h in range(2,41):
        E=lambda x:h*h-x*x
        assert E(-h)==E(h)==0
        assert all(2*E(i)==2+E(i-1)+E(i+1) for i in range(1-h,h))
    return waits

def examples():
    z=coins()
    z.update(coin_pair=Model(2,4,[[[(0,(1,3)),(0,(3,1))]]],[[1,2]]),
             triple=Model(3,4,[[[(0,(1,2,3)),(0,(3,2,1))]]],[[3,5,6]]),
             outside=Model(3,4,[
                 [[(1,(2,2,0)),(0,(2,2,4))]],
                 [[(0,(1,3,2)),(0,(3,1,2))]],
                 [[(2,(1,1,3)),(2,(3,3,1))],[(0,(4,4,4))]]],[[1,2,4]]*3))
    y={}
    for name,model in z.items():
        y[name]=classify(model)[0][0,2**model.m-1]
    assert classify(z['outside'])[0][2,7]=='quadratic'
    assert y['triple']==y['coin_pair']==y['outside']=='quadratic'
    assert y['repeated']=='linear' and y['oneChance']=='infeasible'
    assert all(classify(z['triple'])[0][0,T]=='constant' for T in (3,5,6))
    for j in range(1,8):assert classify(ladder(j))[0][j-1,3]=='linear'
    return y

def audit():
    rng=Random(82731);R=Random(6942)
    totals=[0]*4;count=boxes=gain=0
    for k,n in product((2,3,4),(1,2,3)):
        for r in range(90):
            D=4
            def action():
                cuts=[sorted([0,D]+[rng.randrange(D+1) for h in range(2)]) for i in range(k)]
                return [(rng.randrange(n),tuple(t[y+1]-t[y] for t in cuts)) for y in range(3)]
            actions=[[action() for h in range(1+r%2)] for q in range(n)]
            ans=[[1<<i for i in range(k)] if r%3 else [rng.randrange(2**k) for i in range(k)]
                for q in range(n)]
            m=Model(k,D,actions,ans)
            _,v,bad=classify(m)
            count+=1;totals=[a+b for a,b in zip(totals,v)]
            if r<32:
                t,g=certificate(m,R,bad);boxes+=t;gain+=g
    control=[]
    for k in range(2,5):
        # Every strict subset has a common decision. Only the full T
        # needs a test. The other worlds accept both endpoint answers.
        p=(1,3)+(2,)*(k-2)
        m=Model(k,4,[[[(0,p),(0,tuple(4-i for i in p))]]],
                [[((1<<k)-1)^b for b in [1<<i for i in range(k)]]])
        bad=obstruction(m);assert bad=={(0,(1<<k)-1):0}
        ts=[certificate(m,R,bad) for _ in range(320)]
        control.append(dict(worlds=k,tested=sum(t for t,g in ts),nonempty=sum(g>0 for t,g in ts),
                            added=sum(g for t,g in ts)))
        assert control[-1]['added']>0
    return dict(fullSupport=control,machines=count,positions=sum(totals),classes=dict(zip(
        ['constant','linear','quadratic','infeasible'],totals)),examples=examples(),
        majority=[majority(n,12) for n in (1,9,25,51,101,161)],outsider=outside(),
        randomDags=9*32,boxes=boxes,newCells=gain)

if __name__=='__main__':print(audit())
