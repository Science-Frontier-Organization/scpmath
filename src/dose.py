"""Sharp compatibility and minimum contamination, ordered selection regimes.
Input box = sequence of (lower[00,10,01,11], upper[00,10,01,11]).
Integer units: 100 for percentages, 1 for binary full units. A rational input
can use the common denominator as the mass. No packages or floating LP.
"""
from itertools import combinations,combinations_with_replacement,product
from math import comb
from random import Random
from gating import table,feasible

def solve(box,n,eta=0):
    assert n>=eta>=0 and box
    for low,high in box:
        assert len(low)==len(high)==4 and all(0<=x<=y<=n for x,y in zip(low,high))
    # Work in unnormalized counts of successes of the conforming population.
    c0=r0=0
    c1=r1=n-eta
    alpha=beta=lam=0
    needs=[]
    for low,high in reversed(box):
        a,t,c,r=low
        A,T,C,R=high
        alpha=max(alpha,a-eta)
        lam=max(lam,t-eta)
        beta=max(beta,lam-A)
        total=max(lam,alpha+beta)
        if alpha>A or total>T:return None
        needs.append((alpha,beta,total))
        c0,c1=max(c0,c-eta),min(c1,C)
        r0,r1=max(r0,r-eta),min(r1,R)
    c=max(c0,alpha)
    r=max(r0,c+beta,total)
    if c>c1 or r>r1:return None
    # Construct A_j and B_j. The caps Aprev,Bprev both matter.
    ans=[]
    a0,b0=c,r-c
    for (lo,hi),(alpha,beta,t) in zip(box,reversed(needs)):
        a=min(a0,hi[0],t-beta)
        b=t-a
        assert alpha<=a<=a0 and beta<=b<=b0
        good=(a,t,c,r)
        assert all(x-eta<=z<=y for x,y,z in zip(lo,hi,good))
        ans.append(good)
        a0,b0=a,b
    return ans

def scaled(box,k):
    return [tuple(tuple(k*x for x in arr) for arr in row) for row in box]

def twice_min(box,n):
    # Every active constraint has slope at most 2 and integer intercept.
    big=scaled(box,2)
    lo,hi=-1,2*n
    while hi>lo+1:
        mid=(lo+hi)//2
        if solve(big,2*n,mid) is None:lo=mid
        else:hi=mid
    return hi

def minimal_witness(box,n,eta=0):
    if solve(box,n,eta) is not None:return []
    for d in range(1,min(4,len(box))+1):
        for idx in combinations(range(len(box)),d):
            if solve([box[i] for i in idx],n,eta) is None:return list(idx)
    raise AssertionError('no witness on four regimes')

def allgood(d,n):
    # Independent exhaustive ground truth by assigning units to thresholds.
    atoms=[(0,)*(4*d)]
    for u,k in product(range(2),range(d+1)):
        row=[]
        for j in range(d):
            v=int(j>=k)
            row.extend([int(not u and not v),1-v,1-u,1])
        atoms.append(tuple(row))
    out={tuple(map(sum,zip(*t))) for t in combinations_with_replacement(atoms,n)} if n else {(0,)*(4*d)}
    assert len(out)==comb(n+2*d+2,n)
    return out

def mix_box(d,n,rng):
    def generate():
        p=rng.randrange(5)
        if p==0:return 0,n
        if p==1:return (rng.randrange(n+1),)*2
        return sorted([rng.randrange(n+1),rng.randrange(n+1)])
    return [tuple(zip(*(generate() for i in range(4)))) for j in range(d)]

def truth(box,n,eta,tables):
    bounds=[p for a,b in box for p in zip(a,b)]
    return any(all(x-eta<=z<=y for (x,y),z in zip(bounds,p)) for p in tables[n-eta])

def audit():
    # Exact tables on 3 regimes, binary and two-person marginals.
    tests=0
    for n in [1,2]:
        real=allgood(3,n)
        for u in product(range(n+1),repeat=12):
            box=[(u[t:t+4],u[t:t+4]) for t in (0,4,8)]
            assert (solve(box,n) is not None)==(u in real)
            tests+=1
    rng=Random(76226)
    instances=0;cuts=0;halves=0
    for d,n,reps in [(2,2,160),(3,2,160),(4,2,120),(5,1,320)]:
        tables=[allgood(d,j) for j in range(2*n+1)]
        for _ in range(reps):
            box=mix_box(d,n,rng)
            big=scaled(box,2)
            k=twice_min(box,n)
            exact=next(t for t in range(2*n+1) if truth(big,2*n,t,tables))
            assert k==exact
            instances+=1;halves+=k%2
    for d in range(5,11):
        for _ in range(80):
            n=100
            box=mix_box(d,n,rng)
            k=twice_min(box,n)
            if k:
                big=scaled(box,2)
                idx=minimal_witness(big,2*n,k-1)
                assert 1<=len(idx)<=4 and twice_min([box[i] for i in idx],n)==k
                cuts+=1
    def broad():return [[0]*4,[100]*4]
    box=[broad() for _ in range(4)]
    box[0][1][1]=60;box[1][0][0]=50;box[2][1][0]=10;box[3][0][1]=40
    assert minimal_witness(box,100)==[0,1,2,3]
    assert twice_min(box,100)==20
    good=solve(box,100,10)
    demo=dict(box=box,eta=10,good=good,tripleSolutions=[
        dict(doses=idx,good=solve([box[i] for i in idx],100)) for idx in combinations(range(4),3)])
    cases={}
    for name in ('reference','meaning_changes','text_also_opens','willingness_changes','selected_reversal','hidden_spill'):
        if name=='hidden_spill':p=[[40,60,50,80],[15,40,40,80]]
        else:
            t=table(name)
            p=[t['s0']['y'],t['s1']['y']]
        box=[(x,x) for x in p]
        k=twice_min(box,100)
        assert (k==0)==feasible(p[0]+p[1],100)
        cases[name]=dict(percent=k/2,goodInHalfUnits=solve(scaled(box,2),200,k))
    return dict(unit='percent in examples unless half units',
        exactThreeDoses=tests,randomBoxesCheckedAgainstAtoms=instances,
        withHalfIntegerOptimum=halves,cutsIn480LongerTests=cuts,fourNecessary=demo,cases=cases)
if __name__=='__main__':print(audit())
