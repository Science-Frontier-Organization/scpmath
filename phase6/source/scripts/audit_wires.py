"""Exhaustive small matching/cut joint tests. Toy sizes do not certify asymptotic thresholds."""
from itertools import combinations, permutations, product
from math import comb
from fractions import Fraction
from collections import Counter
import json


def pm(xs):
    if not xs:
        yield ()
    else:
        for j in range(1,len(xs)):
            e = (xs[0],xs[j])
            for tail in pm(xs[1:j]+xs[j+1:]):
                yield (e,)+tail


def pairs(h,bip):
    if bip:
        return list(product(range(h),range(h,2*h))), [tuple(zip(range(h),p)) for p in permutations(range(h,2*h))]
    return list(combinations(range(2*h),2)),list(pm(tuple(range(2*h))))


def model(h,bip):
    es,PP = pairs(h,bip)
    m=len(es)
    edge={e:1<<i for i,e in enumerate(es)}
    tests=[]
    marginal=Counter()
    rank=Counter()
    for p in PP:
        truth=sum(edge[e] for e in p)
        for special in p:
            for bits in range(1<<h):
                c=[None]*(2*h)
                for i,(a,b) in enumerate(p):
                    c[a]=bits>>i&1
                    c[b]=c[a]^int((a,b)==special)
                assert sum(c)%2
                marginal[tuple(c)]+=1
                X=sum(edge[e] for e in es if c[e[0]]!=c[e[1]])
                assert X&truth == edge[special]
                tests.append((truth,X,edge[special]))
                rank[edge[special]]+=1
    N=len(tests)
    assert len(set(rank.values()))==1
    L2=Fraction(sum(z*z for z in marginal.values())*(1<<(2*h-1)),N*N)
    assert L2<=2*h
    # Aggregate the joint table since the statistic of an OR depends on (X,special) alone.
    table=Counter((x,s) for _,x,s in tests)
    if h<=3:
        Eset=list(range(1,1<<m))
    else:
        Eset=[sum(1<<i for i in sel) for j in range(1,5) for sel in combinations(range(m),j)]
    peak=eq=0
    for E in Eset:
        val=sum(t for (x,s),t in table.items() if s&E and not E&~x)
        peak=max(peak,val)
        if m*val==N:
            eq+=1
    # Classification of all common-edge pairs of canonical ORs by intersections.
    by_e={}
    for e in es:
        b=edge[e]
        candidates=[b]+[b|edge[f] for f in es if f!=e and set(e)&set(f)]
        by_e[b]=candidates
    bad=hit=0
    for b,L in by_e.items():
        for u,v in combinations(L,2):
            E=u|v
            active=[e for e in es if E&edge[e]]
            vertices=set(sum(active,()))
            triangle=len(active)==len(vertices)==3
            common=any(s==b and not E&~x for x,s in table)
            # Small n may force extra pairs. The triangle obstruction always applies.
            if triangle:
                bad+=1
                assert not common
            if common:
                hit+=1
            if h>=4:
                assert common!=triangle
    if h>=4 and not bip:
        assert hit and bad
    if bip:
        assert not bad
    return dict(h=h,bipartite=bip,variables=m,perfect_matchings=len(PP),
                tests=N,l2=str(L2),or_graphs=len(Eset),max_or_ratio=str(Fraction(m*peak,N)),
                saturated_ors=eq,triangles=bad,positive_pair_intersections=hit)


def compatible_extras():
    # For all possible equality graphs, add a disjoint-as-edges matching,
    # including terms incident with singleton vertices and ordinary same-side chords.
    n=8
    edges=list(combinations(range(n),2))
    parts=set()
    for p in pm(tuple(range(n))):
        for k in range(2,len(p)+1):
            parts.update(combinations(p,k))
    families=[[(0,1)],[(0,1),(0,2)],[(0,1),(2,3)],[(0,1),(1,2),(2,3),(0,3)]]
    checks=0
    for E in families:
        V=set(sum(E,()))
        cols=[z for z in range(1<<n) if all((z>>a^z>>b)&1 for a,b in E)]
        for M in parts:
            if set(E)&set(M):
                continue
            total=sum(all(not ((z>>a^z>>b)&1) for a,b in M) for z in cols)
            assert (total<<len(M))>=len(cols)
            checks+=1
    return dict(vertices=n,edges=len(edges),extras=checks)


def test_triangle_map():
    checks=0
    for h in (2,3,4):
        es,PP=pairs(h,False)
        # Greedy edge-disjoint triangles, allowing shared vertices.
        bits={e:1<<i for i,e in enumerate(es)}
        used=set()
        groups=[]
        for a,b,c in combinations(range(2*h),3):
            tri=[(a,b),(a,c),(b,c)]
            if not used.intersection(tri):
                used.update(tri)
                for e,f in combinations(tri,2):
                    groups.append(bits[e]|bits[f])
        groups.extend(bits[e] for e in es if e not in used)
        assert len(groups)==len(es)
        def mapping(x):
            return sum(1<<i for i,g in enumerate(groups) if x&g)
        for c in range(1<<(2*h)):
            if not c.bit_count()%2:
                continue
            y=sum(bits[a,b] for a,b in es if not (c>>a^c>>b)&1)
            for p in PP:
                x=sum(bits[e] for e in p)
                assert mapping(x)&~mapping(y)
                if (x&~y).bit_count()==1:
                    assert (mapping(x)&~mapping(y)).bit_count()==1
                checks+=1
    return dict(odd_cut_pair_checks=checks)


def test_oriented_map():
    checks=changed=0
    for h in (2,3,4):
        es,PP=pairs(h,True)
        for c in range(1<<(2*h)):
            if not c.bit_count()%2:
                continue
            y={(a,b) for a,b in es if not (c>>a^c>>b)&1}
            deg=Counter(u for e in y for u in e)
            mapped=y|{(a,b) for a,b in es if deg[a]+deg[b]>h}
            changed+=int(mapped!=y)
            for p in PP:
                assert set(p)-mapped
                checks+=1
    return dict(odd_cut_pair_checks=checks,modified=changed)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(models=[model(h,bip) for h in (2,3,4) for bip in (True,False)],
                          extras=compatible_extras(),triangles=test_triangle_map(),
                          reverse=test_oriented_map()),indent=2,sort_keys=True))
