"""Checks for CIRCULATIONS.md. No external packages, no random choices."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import prod, comb

def reach(es, s):
    v={s}
    while True:
        w=v|{j for i,j in es if i in v}
        if w==v:return v
        v=w

def dag(es):
    return all(i not in reach(es,j) for i,j in es)

def canonical(es, r, s):
    chosen=set()
    for v in r-{s}:
        tails=sorted(i for i,j in es if j==v)
        if not tails:return False
        chosen.add((tails[0],v))
    return reach(chosen,s)==r

def mobius(a):
    a=list(a)
    for i in range(len(a).bit_length()-1):
        for m in range(len(a)):
            if m&(1<<i):a[m]-=a[m^(1<<i)]
    return a

def allgraphs(E):
    for m in range(1<<len(E)):
        yield tuple(e for i,e in enumerate(E) if m&(1<<i))

def coefficient_checks():
    tests=Counter()
    for m in range(4):
        t=m+1
        E=tuple((i,j) for i in range(t) for j in range(1,t+1) if i!=j)
        for whole in (False,True):
            V=set(range(t+1))
            def indicator(es):
                r=reach(es,0)
                return int(V==r if whole else t in r)
            co=mobius(map(indicator,allgraphs(E)))
            for es,k in zip(allgraphs(E),co,strict=True):
                R=V if whole else {0,t}.union(*es)
                par=canonical(es,R,0)
                rev=whole or canonical(tuple((j,i) for i,j in es),R,t)
                sign=(-1)**(len(es)-len(R)+1)
                ok=par and rev
                assert k==sign*int(ok and dag(es))
                tests['coefficients']+=1
                if k:tests['nonzero']+=1
                if ok and not dag(es):tests['forest_false_positives_without_cycle_test']+=1
    return dict(tests)

# Compute cycle classes by enumerating simple cycles. Edge IDs allow two copies.
def blocks(es):
    n=1+max((max(e) for e in es),default=-1)
    arcmap={(i,j):[k for k,e in enumerate(es) if e==(i,j)] for i,j in set(es)}
    out=[]
    for r in range(2,n+1):
        for path in permutations(range(n),r):
            if path[0]!=min(path):continue
            for ids in product(*(arcmap.get(p,[]) for p in zip(path,path[1:]+path[:1]))):
                B=set(ids)
                for C in out[:]:
                    if B&C:
                        out.remove(C)
                        B.update(C)
                out.append(B)
    return [(tuple(es[i] for i in sorted(B)),set().union(*(es[i] for i in B))) for B in out]

def big(bs,d):
    return set().union(*(V for E,V in bs if len(E)-len(V)+1>d))

def structure():
    counts=Counter()
    for E in (tuple(permutations(range(4),2)),tuple(permutations(range(3),2))*2):
        mask={}
        for m,es in enumerate(allgraphs(E)):
            B=blocks(es)
            assert sum(len(V)-1 for _,V in B)<=4
            assert bool(B)!=dag(es)
            assert sum(map(lambda b:len(b[0]),B))==sum(i in reach(es,j) for i,j in es)
            mask[m]=[big(B,d) for d in (0,1,2,3,4)]
            for i in range(len(E)):
                if m&(1<<i):
                    for s,t in zip(mask[m^(1<<i)],mask[m]):
                        assert s<=t
                        counts['one_edge_deletion']+=1
            counts['graphs']+=1
    return dict(counts)

@lru_cache(None)
def boundaries(n,es,q):
    counts=Counter()
    for x in product(range(q),repeat=len(es)):
        a=[0]*n
        for f,(i,j) in zip(x,es):
            a[i]+=f
            a[j]-=f
        counts[tuple(a)]+=1
    return counts

def parity_split(n,A,B,q,c=None):
    a=boundaries(n,A,q)
    b=boundaries(n,B,q)
    return sum(count*b[tuple(-t for t in x)] for x,count in a.items()
               if c is None or sum(t!=0 for t in x)<=c)

def flow():
    counts=Counter()
    # Six directed edges, fixed ownership. Degrees of the incidence
    # kernel never exceed four. Q=8 suffices on these three vertices.
    A=((0,1),(1,2),(2,0))
    B=tuple((j,i) for i,j in A)
    for a in allgraphs(A):
        for b in allgraphs(B):
            es=a+b
            bs=blocks(es)
            for q in (2,4,8):
                n=parity_split(3,a,b,q)
                direct=boundaries(3,es,q)[(0,0,0)]
                assert n==direct
                assert n==prod(boundaries(3,C,q)[(0,0,0)] for C,_ in bs)
                if dag(es):assert n==1
                if any(len(C)-len(V)+1<q for C,V in bs):assert n%2==0
                counts['capacities']+=1
            for d in range(1,5):
                q=1<<d.bit_length()
                c=len(big(bs,d))
                n1=parity_split(3,a,b,q)
                n2=parity_split(3,a,b,8,c)
                assert (n1*n2)%2==int(dag(es))
                if n2%2!=int(dag(es)):counts['truncated_second_wrong']+=1
                if n1%2!=int(dag(es)):counts['first_alone_wrong']+=1
                counts['two_levels']+=1
    # One larger block and one small block sharing only an articulation.
    a=((0,1),(0,2),(0,3))
    b=((2,1),(1,0),(3,0))
    B=blocks(a+b)
    assert sorted(len(E)-len(V)+1 for E,V in B)==[1,2]
    assert big(B,1)=={0,1,2}
    assert parity_split(4,a,b,2)==6
    assert parity_split(4,a,b,2,0)==1
    for q in (2,4,8,16):
        assert parity_split(4,a,b,q)==q*comb(q+1,2)
    # Two enabled copies of the same direction on a directed circuit.
    assert parity_split(2,((0,1),(1,0)),((0,1),),2)==3
    for q in (2,4,8,16,32,64,128):
        for d in range(1,q):
            for j in range(d):
                assert comb(q-1+d-j,d)%2==0
                counts['half_open']+=1
    return dict(counts)

if __name__=='__main__':
    import json
    print(json.dumps(dict(coefficients=coefficient_checks(),structure=structure(),flow=flow()),
                     sort_keys=True,indent=2))
