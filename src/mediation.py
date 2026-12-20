"""H1. Pure serial mediation as a constrained transport problem.
One tuple per equally weighted unit under each randomized source.
The assignment implementation is for small exhaustive examples.
"""
from itertools import product,permutations,combinations_with_replacement
from random import Random
from collections import Counter
from math import inf

def code(z,x):
    u=(z,)+x+(0,)
    return tuple(a^b for a,b in zip(u,u[1:]))
def hamming(u,v):return sum(a!=b for a,b in zip(u,v))
def jumps(x,y):
    e=(1,)+tuple(a^b for a,b in zip(x,y))
    return tuple(j for j in range(1,len(e)) if e[j-1]<e[j])
def maps(z,f):
    a=[]
    for h in f:z=h[z];a.append(z)
    return tuple(a)

def costs(A,B,monotone=False):
    # entries are (number of restarts, last affected stage), indexed from 1
    assert len(A)==len(B) and A
    E={}
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            if monotone and x[0]>y[0]:continue
            u,v=code(0,x),code(1,y);k=hamming(u,v)
            assert k%2==1
            E[i,j]=((k-1)//2,next(a for a,(b,c) in enumerate(zip(u,v)) if b!=c))
    return E
def assignment(A,B,monotone=False):
    n=len(A);d=len(A[0]);E=costs(A,B,monotone)
    def optimum(c):
        cost={0:0}
        for i in range(n):
            nxt={}
            for mask,x in cost.items():
                for j in range(n):
                    if (mask>>j)&1 or (i,j) not in E:continue
                    f=c(*E[i,j])
                    if f==inf:continue
                    key=mask|(1<<j)
                    nxt[key]=min(nxt.get(key,inf),x+f)
            cost=nxt
        return cost.get(2**n-1,inf)
    a=optimum(lambda k,t:k)
    if a==inf:return None
    out=dict(population=n,minRestarts=a,minExceptions=optimum(lambda k,t:int(k>0)))
    if not a:
        out['effects']=[[optimum(lambda k,t:inf if k else int(t>=i)),
                  -optimum(lambda k,t:inf if k else -int(t>=i))]
                  for i in range(1,d+1)]
    return out

def brute(A,B,monotone=False):
    d=len(A[0]);n=len(A);u=[];v=[];profiles=[]
    for perm in permutations(B):
        if monotone and any(x[0]>y[0] for x,y in zip(A,perm)):continue
        c=[len(jumps(x,y)) for x,y in zip(A,perm)]
        u.append(sum(c));v.append(sum(x>0 for x in c))
        if not sum(c):profiles.append(tuple(sum(a[i]!=b[i] for a,b in zip(A,perm))
                                           for i in range(d)))
    if not u:return None
    out=dict(population=n,minRestarts=min(u),minExceptions=min(v))
    if profiles:out['effects']=[[min(c),max(c)] for c in zip(*profiles)]
    return out

def cuts(A,B):
    d=len(A[0]);k=[]
    for j in range(d):
        p=sum(all(x[j]!=y[j] or x[j:]==y[j:] for x,y in zip(A,C)) for C in permutations(B))
        k.append(p)
    return k

def audit():
    toy=[(0,0),(0,1),(1,0),(1,1)]
    reach=[];cases=0
    for d in range(1,8):
        pairs={(maps(0,x),maps(1,x)) for x in product(toy,repeat=d)}
        assert len(pairs)==2**d*(d+1)
        reach.append(len(pairs))
        for x,y in product(product([0,1],repeat=d),repeat=2):
            g=len(jumps(x,y))
            assert hamming(code(0,x),code(1,y))==1+2*g
            assert ((x,y) in pairs)==(not g)
            cases+=1
    rng=Random(235711);numbers=Counter()
    def confirm(A,B):
        for mono in (False,True):
            t=assignment(A,B,mono)
            assert t==brute(A,B,mono)
            numbers['infeasible' if t is None else 'exceptions' if t['minExceptions'] else 'pure']+=1
    for d,n in [(2,3),(3,2)]:
        S=list(combinations_with_replacement(product(range(2),repeat=d),n))
        for A,B in product(S,repeat=2):confirm(A,B)
    for n in range(2,7):
        for _ in range(24):
            d=rng.randrange(2,8)
            A,B=[[tuple(rng.randrange(2) for j in range(d)) for i in range(n)] for k in (0,1)]
            confirm(A,B)
    def rows(s):return [tuple(map(int,t)) for t in s.split()]
    A=rows('0000 0010');B=rows('1000 1111')
    sep=cuts(A,B)
    assert min(sep)>0 and assignment(A,B)['minExceptions']==1
    # Equal-weight population with either endpoint of each simultaneous
    # survival profile, despite having exactly the same observed paths.
    A1=[(0,)+t for t in product(range(2),repeat=3)]
    B1=[(1,)+t for t in product(range(2),repeat=3)]
    assert assignment(A1,B1,True)['effects']==[[8,8],[0,8],[0,8],[0,8]]
    return dict(paths=cases,reachable=reach,transports=dict(numbers),
        eachCut=sep,combined=assignment(A,B,True),hidden=assignment(A1,B1,True))
if __name__=='__main__':print(audit())
