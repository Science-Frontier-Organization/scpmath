"""Exact finite tests for Sa1-Sa5. No randomness."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import factorial, perm, comb
from pathlib import Path
import sys, json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from audit_orbit import closure, code, merge
if not __debug__:
    raise SystemExit('enable assertions')


def moments(r,L,k):
    good=set(range(r))
    pairs=list(product(range(L),range(r)))
    choices=[tuple(i*k+x for i,x in enumerate(t)) for t in product(range(k),repeat=r)]
    counts=Counter()
    for pool in product(pairs,repeat=r*k):
        hits=sum({pool[i][0] for i in row}==good and {pool[i][1] for i in row}==good
                 for row in choices)
        counts[hits]+=1
    total=sum(counts.values())
    assert total==len(pairs)**(r*k)
    p=F(factorial(r)**2,(L*r)**r)
    assert sum(t*c for t,c in counts.items())==total*p*k**r
    d=F(sum(t*t*c for t,c in counts.items()),total*k**(2*r))/p**2
    formula=sum(F(comb(r,x)*(k-1)**(r-x),k**r)*F((L*r)**x,perm(r,x)**2)
                for x in range(r+1))
    assert d==formula
    return dict(r=r,L=L,k=k,tables=total,p=str(p),second=str(d))


def layout():
    # Old logic: one variable with labels 0 and 1, two data slots for each.
    # Source 0, heads 1..4 old pools, 5..8 anonymous, old test 9, ABP new.
    L,r=4,2
    V=(5,6,7,8)
    Pa,Qa=((10,11),(12,13))
    B=(14,15)
    J=(16,17)
    h=9
    base={(0,0,v) for v in range(1,5)}|{(h,h,v) for v in (*Pa,*Qa,*B)}
    goal=merge([h,*J],iter(range(18,25)).__next__,base)
    assert goal==19
    canonical=Counter()
    internal=defaultdict(Counter)
    cases=deletions=0
    # For fixed label and selected old pool pairs the unobserved placement
    # of inactive symbols is still uniform given the entire ordered truth set.
    for place in permutations(V):
        for t in [0,1]:
            a,b=place[t],place[t+2]
            U=set(V)-{a,b}
            old={(a,b,h)}
            for p,q in product(permutations([1,2]),permutations([3,4])):
                used={(p[0],q[0],a),(p[1],q[1],b)}
                for P,Q,sel,snd in product(*map(permutations,(Pa,Qa,U,B))):
                    e=base|old|used|set(zip(P,Q,sorted(U)))|set(zip(sel,snd,J))
                    assert len(e)==goal and closure(e)==set(range(goal+1))
                    for x in e:
                        assert goal not in closure(e-{x})
                        deletions+=1
                    canonical[code(e,goal)]+=1
                    internal[t,frozenset(e)][place[1-t],place[3-t]]+=1
                    cases+=1
    for c in internal.values():
        assert len(c)==2 and len(set(c.values()))==1
    assert len(canonical)==1
    # All post-candidates set to 1; no negative table may acquire h.
    tests=0
    for place in permutations(V):
        post=set(product(Pa,Qa,V))|set(product(V,B,J))
        for mask in product([0,1],repeat=6):
            x=base|post
            for i in range(2):
                if mask[i]:
                    x.add((1,3,place[i]))
                if mask[i+2]:
                    x.add((2,4,place[i+2]))
                if mask[i+4]:
                    x.add((place[i],place[2+i],h))
            ok=any(mask[i] and mask[i+2] and mask[i+4] for i in range(2))
            assert (goal in closure(x))==ok
            tests+=1
    return dict(layouts=cases,isolated=0,deletions=deletions,codes=len(canonical),
                view_classes=len(internal),post_tables=tests,hidden_bijections=2)


def posterior():
    # r=2,L=3. Exhaustive conditioning, even if unused choices equal the chosen.
    r,L,k=2,3,2
    pairs=list(product(range(L),range(r)))
    records=defaultdict(Counter)
    trials=0
    for pool in product(pairs,repeat=r*k):
        for row in product(range(k),repeat=r):
            used=tuple(pool[i*k+j] for i,j in enumerate(row))
            if {x for x,y in used}!={0,2} or {y for x,y in used}!={0,1}:
                continue
            free=tuple(pool[i*k+1-j] for i,j in enumerate(row))
            records[row,used][free]+=1
            trials+=1
    assert len(records)==16
    for c in records.values():
        assert len(c)==36 and set(c.values())=={1}
    return dict(views=len(records),layouts_indices=trials,unobserved_each=36)


if __name__=='__main__':
    print(json.dumps(dict(moments=[moments(*x) for x in
        [(1,2,3),(2,2,2),(2,3,2),(2,4,2),(2,3,3),(3,4,1)]],
        layout=layout(),posterior=posterior()),indent=2,sort_keys=True))
