"""Comparison with direct enumeration. Probabilities use exact integers."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as F
from math import factorial, comb
from pathlib import Path
import sys, json
sys.path.insert(0,str(Path(__file__).resolve().parent))
import uniform as u

SEED=202612221204
if not __debug__:
    raise SystemExit('enable assertions')


def gen(n,es):
    R={1}
    while True:
        S=R|{v for a,b,v in es if a in R and b in R}
        if S==R:
            return n in R
        R=S


def odd(n,es):
    R=list(range(2*n+1))
    for a,b in es:
        i,j=R[a],R[b]
        R=[j if z==i else z for z in R]
    return not any(v%2 for v in Counter(R[1:]).values())


def all_rel(n):
    universe=[(x,y,z) for x in range(1,n) for y in range(1,n)
              for z in range(2,n+1) if z not in (x,y)]
    return {s for k in range(1,n) for s in combinations(universe,k)
            if gen(n,s) and all(not gen(n,s[:i]+s[i+1:]) for i in range(k))}


def all_odd(n,bip):
    universe=(list(product(range(1,n+1),range(n+1,2*n+1))) if bip else
              list(combinations(range(1,2*n+1),2)))
    return {s for k in range(n,2*n) for s in combinations(universe,k)
            if odd(n,s) and all(not odd(n,s[:i]+s[i+1:]) for i in range(k))}


def trial(mode,n):
    g=mode=='gen'
    b=mode=='bip'
    truth=all_rel(n) if g else all_odd(n,b)
    tot=u.rel_total(n) if g else (u.bip(n,n) if b else u.plain(2*n))
    assert len(truth)==tot
    out=set()
    fn=u.rel_unrank if g else (u.bip_unrank if b else u.plain_unrank)
    for i in range(tot):
        e=fn(n,i)
        assert e not in out
        out.add(e)
        if g:
            assert u.rel_rank(n,e)==i
    assert out==truth
    return tot


def check(n):
    hist=u.rel_sizes(n)
    total=sum(x for _,x in hist)
    full=hist[-1][1]
    assert full*2>=(total-full)*(n-1)
    assert full*4**(n-1)>=factorial(n-1)**2
    # Independent postorder path recurrence.
    k=n-1
    # In the triangular recurrence r(i,0)=1, r(0,j)=0 for j>0.
    if k:
        row=[1]+[0]*k
        for i in range(1,k+1):
            row=[(sum(row[j]*(j+1) for j in range(z+1)) if z<=i else 0)
                 for z in range(k+1)]
    assert row[k]==u.tree_count(k,1)
    return dict(n=n,total=total,not_full_fraction=str(F(total-full,total)),
                relaxed=row[k],bits=total.bit_length())


def cube():
    # AND of two independent ORs. All k^2 minterms, partitions into subcubes.
    out={}
    for k in range(1,6):
        exact=0
        for p in [F(1,8),F(1,4),F(1,2),F(3,4)]:
            mass=sum(p**2*(1-p)**(i+j) for i in range(k) for j in range(k))
            assert mass==(1-(1-p)**k)**2
            exact+=1
        out[k]=exact
    return out


def larger():
    batches={}
    for mode,n in [('gen',80),('odd',32),('bip',23)]:
        batch=u.draw(mode,n,64,SEED)
        for rec in batch['samples']:
            e=rec['positive']
            yes=gen if mode=='gen' else odd
            assert yes(n,e)
            assert all(not yes(n,e[:i]+e[i+1:]) for i in range(len(e)))
            if mode=='gen':
                assert u.rel_rank(n,e)==rec['rank']
        batches[mode]=dict(n=n,total=batch['total'],samples=len(batch['samples']),
                           deletions=sum(len(s['positive']) for s in batch['samples']))
    return batches


if __name__=='__main__':
    stats=dict(gen={n:trial('gen',n) for n in (2,3,4,5)},
               odd={n:trial('odd',n) for n in (1,2,3)},
               bip={n:trial('bip',n) for n in (1,2,3,4)},
               counts=[check(n) for n in (2,3,4,5,8,16,32,64,100)],
               seed=SEED,larger=larger(),subcubes=cube())
    print(json.dumps(stats,sort_keys=True,indent=2))
