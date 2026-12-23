"""Search uniform binary examples for adaptive witnesses of multiplicity m-1.
No relaxation of the product. Enumerate nondominated missing points.
"""
from itertools import product,permutations
from functools import lru_cache
from math import prod,comb
from collections import Counter
from random import Random
import sys,json

def bits(a):
    while a:
        yield (a&-a).bit_length()-1
        a &= a-1

def subs(m):
    s=m
    while True:
        yield s
        if not s: return
        s=(s-1)&m

def cubes(n,m):
    N=1<<n
    masks=[]
    for colors in product(range(m),repeat=n):
        masks.append(tuple(sum(1<<j for j,c in enumerate(colors) if c==i) for i in range(m)))
    return [[tuple(sum(1<<(x^e) for e in subs(S)) for S in t) for t in masks] for x in range(N)]

def cube_reps(n):
    N=1<<n
    tr=[]
    for p in permutations(range(n)):
        for a in range(N):
            tr.append([1<<(a^sum(1<<p[b] for b in bits(x))) for x in range(N)])
    seen=set()
    for D in range(1,1<<N):
        if D in seen: continue
        for t in tr: seen.add(sum(t[b] for b in bits(D)))
        yield D

def check(n,m,ds,budget=0):
    N=1<<n
    groups=cubes(n,m)
    c=Counter()
    def cost(e):
        return prod(a.bit_count() for a in e)
    def dominates(a,b):
        return all(x&~y==0 for x,y in zip(a,b))
    class Limited(Exception):pass
    for D in ds:
        c['tested']+=1
        rows=[groups[x] for x in bits(D)]
        threshold=N*D.bit_count()**(m-1)
        # Every distance-one neighbor of a center must occur in at least one output.
        if all(D>>x&1 or any(D>>(x^1<<j)&1 for j in range(n)) for x in range(N)):
            c['dominating']+=1
            continue
        @lru_cache(None)
        def go(e):
            if budget and go.cache_info().misses>budget: raise Limited
            c['nodes']+=1
            best=None
            for choices in rows:
                if any(dominates(t,e) for t in choices): continue
                alts=set()
                for t in choices:
                    a=tuple(sorted(x|y for x,y in zip(t,e)))
                    if cost(a)<threshold: alts.add(a)
                if not alts:return None
                if best is None or len(alts)<len(best): best=alts
            if best is None:return e
            minimal=[]
            for a in sorted(best,key=cost):
                # Symmetric arms, componentwise domination after sorting is sufficient.
                if any(dominates(b,a) for b in minimal):continue
                minimal.append(a)
                h=go(a)
                if h is not None:return h
            return None
        try:
            solution=go((D,)*m)
            if solution is not None:
                assert cost(solution)<threshold
                assert all(any(dominates(t,solution) for t in row) for row in rows)
                return dict(n=n,m=m,D=D,A=solution,stats=dict(c))
        except Limited:
            c['cut']+=1
    return dict(n=n,m=m,stats=dict(c))

if __name__=='__main__':
    n,m=map(int,sys.argv[1:3])
    print(json.dumps(check(n,m,cube_reps(n)),sort_keys=True))
