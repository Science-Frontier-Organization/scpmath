"""Check the uniform object and language measures without postorder sampling."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from moment_tree import make_engine


def canonical(children):
    # Root first, breadth-first by ordered edges. Sink is already named.
    n=len(children)
    new={0:0,n:1}
    q=[n]
    result=[]
    for v in q:
        row=[]
        for y in children[v-1]:
            if y not in new:
                q.append(y)
                new[y]=len(q)
            row.append(new[y])
        result.append(tuple(row))
    return tuple(result) if len(q)==n else None


def skeleton(C):
    used={0}
    def visit(x):
        if x in used:
            return ()
        used.add(x)
        return tuple(visit(y) for y in C[x-1])
    return visit(len(C))


def statistics(C):
    h=[0]
    n=[1]
    reg=[0]
    profile=[(1,)]
    for children in C:
        h.append(max(h[v] for v in children)+1)
        n.append(sum(n[v] for v in children))
        rr=[reg[v] for v in children]
        reg.append(max(rr)+int(rr.count(max(rr))>1))
        profile.append((0,)+tuple(sum(profile[v][i] for v in children if i<len(profile[v]))
                                  for i in range(h[-1])))
    assert sum(profile[-1])==n[-1]
    assert 2**reg[-1]<=n[-1]
    return n[-1],h[-1],profile[-1]


def languages(C,compact,L,H,all_lang):
    # Use short strings to distinguish complete residual languages directly.
    n=len(C)
    k=len(C[0])
    good=0
    for mask in range(1<<n):
        res=[frozenset()]
        for i,row in enumerate(C):
            words={str(a)+w for a,y in enumerate(row) for w in res[y]}
            if mask>>i&1:
                words.add('')
            res.append(frozenset(words))
        minimal=len(set(res))==n+1
        if compact and mask&1:
            assert minimal
        if minimal:
            good+=1
            assert res[-1] not in all_lang
            all_lang.add(res[-1])
            assert max(map(len,res[-1]))==H-1
            assert (L-1)<=(k-1)*n*len(res[-1])
            assert len(res[-1])*(k-1)<=L-1
    return good


def check(k,n,colored):
    reps={}
    freq=Counter()
    count=0
    for C in product(*(product(range(i),repeat=k) for i in range(1,n+1))):
        count+=1
        key=canonical(C)
        if key is None:
            continue
        freq[key]+=1
        reps.setdefault(key,C)
    assert count==factorial(n)**k
    groups=defaultdict(lambda:[0,0])
    obs={(c,t):[0]*4 for c in (False,True) for t in (1,2)}
    all_lang=set()
    mins=0
    for C in reps.values():
        compact=len(set(C))==n
        g=groups[skeleton(C)]
        g[0]+=1
        g[1]+=int(compact)
        L,H,profile=statistics(C)
        if colored:
            mins+=languages(C,compact,L,H,all_lang)
        for (only,t),sums in obs.items():
            if only and not compact:
                continue
            z=sum(a*t**i for i,a in enumerate(profile))
            for i in range(4):
                sums[i]+=z**i
    assert all(n*b>=a for a,b in groups.values())
    if colored:
        assert mins==len(all_lang)
        assert mins*2*n>=len(reps)*2**n
    for (c,t),sums in obs.items():
        assert sums==make_engine(k,c,t)(n,3)
    return dict(k=k,n=n,candidates=count,reachable_labelled=sum(freq.values()),
                numberings=[min(freq.values()),max(freq.values())],
                skeletons=len(groups),relaxed=len(reps),compacted=obs[True,1][0],
                min_conditional_compact=str(min(Fraction(b,a) for a,b in groups.values())),
                languages=mins if colored else None)


if __name__=="__main__":
    print(json.dumps([check(k,n,c) for k,n,c in
        [(2,3,True),(2,4,True),(2,5,True),(2,6,False),(3,3,True),(3,4,False),(4,3,True)]],
        indent=2))
