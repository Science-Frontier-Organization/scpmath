"""Finite decision problems for transferring success between conditions.
Small actions and synchronous observations only. No clinical inferences."""
from itertools import combinations,product
from math import comb
from fractions import Fraction as F
from collections import Counter
def hit(masks,k):
    return all(x&k for x in masks)
def min_policy(masks,n):
    return min((k for k in range(1<<n) if hit(masks,k)),key=int.bit_count,default=None)
def tables():
    # Each input's valid answer sets are tuples of masks, one mask per question.
    out=[]
    acts=2
    pi=list(product(range(acts),repeat=2))
    for size in range(1,5):
        hist=list(product((1,2,3),repeat=2))
        for h in combinations(hist,size):
            masks=[sum(1<<j for j,x in enumerate(pi) if all((m>>a)&1 for m,a in zip(s,x))) for s in h]
            k=min_policy(masks,len(pi)).bit_count()
            for s in range(1,len(pi)+1):
                direct=any(all(any(all((m>>a)&1 for m,a in zip(his,p)) for p in subset) for his in h)
                            for subset in combinations(pi,s))
                assert direct==(k<=s)
            out.append(k)
    return {str(i):out.count(i) for i in sorted(set(out))}
def accuracy():
    rows=[]
    for m in range(1,13):
        for b in range(5):
            k=min(2**b,m)
            c=Counter()
            for subset in combinations(range(m),k):
                c.update(subset)
            assert all(F(c[x],comb(m,k))==F(k,m) for x in range(m))
            rows.append([m,b,str(F(k,m))])
    return rows
def transfer():
    # Nested examples on a finite line with uniform measure. The tight
    # deterministic envelope of all L-Lipschitz loss functions is a tent.
    rows=[]
    for n in range(1,6):
        grid=range(5)
        for L in (0,1,2,4):
            vals=[p for p in product(grid,repeat=n) if all(abs(x-y)<=L for x,y in zip(p,p[1:]))]
            for at in range(n):
                for h in grid:
                    tent=tuple(max(0,h-L*abs(i-at)) for i in range(n))
                    best=min(sum(x) for x in vals if x[at]>=h)
                    assert sum(tent)==best
                    rows.append((n,L,h,at,best))
    return len(rows)
def majority():
    # The P indicators here are deliberately uninterpreted flags. No
    # assumption connecting them to either criterion is built in.
    triples=Counter()
    for z in product((0,1),repeat=7):
        for loss in product((0,1),repeat=2):
            triples[str((int(sum(z)>=4),int(all(z)),int(any(loss))))]+=1
    assert len(triples)==6
    return triples
def coupling():
    # No randomization of the action can distinguish equal condition
    # signals. Paired potential outcome example and observer side info.
    worlds={'same':[(0,0),(1,1)],'flip':[(0,1),(1,0)]}
    assert all(tuple(sum(i) for i in zip(*v))==(1,1) for v in worlds.values())
    return {k:dict(change=sum(a!=b for a,b in v)/2,
                   ifPreviousZero=[b for a,b in v if not a][0]) for k,v in worlds.items()}

def audit():
    t=tables();assert sum(t.values())==255
    # Proper-overlap case where an action can always be selected
    # pairwise, but no action works for all three worlds.
    m=[3,5,6]
    assert min_policy(m,3).bit_count()==2
    assert all(min_policy(z,3).bit_count()==1 for z in combinations(m,2))
    return dict(policyCover=t,exactAccuracy=accuracy(),tentComparisons=transfer(),
                votesWithoutBridge=majority(),pairedPotentialOutcomes=coupling())
if __name__=='__main__':print(audit())
