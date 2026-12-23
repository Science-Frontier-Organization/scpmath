"""W2-W5 finite combinatorial checks. No randomness needed."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
import json
if not __debug__:
    raise SystemExit("require assertions")


def gf_mul(x,y,q):
    if q in {2,3,5}:
        return x*y%q
    assert q==4
    z=0
    while y:
        if y&1:
            z ^= x
        y >>= 1
        x <<= 1
        if x&4:
            x ^= 7
    return z


def list_test(q,k):
    h=q*q
    def add(a,b):
        return (a^b) if q==4 else (a+b)%q
    def eval_poly(c,x):
        y=0
        for a in c:
            y=add(gf_mul(y,x,q),a)
        return y
    F=range(q)
    vectors = [tuple(eval_poly(c,x) for x in F) for c in product(F,repeat=k)]
    counts=Counter()
    perms=set()
    for P,Q in product(vectors,repeat=2):
        dest=[]
        for i,j in product(F,repeat=2):
            b=add(j,P[i])
            dest.append(q*add(i,Q[b])+b)
        assert sorted(dest)==list(range(h))
        perms.add(tuple(dest))
        counts.update(combinations(tuple(enumerate(dest)),k))
    for family,count in counts.items():
        r=len({x//q for x,y in family})
        s=len({y%q for x,y in family})
        assert r*s>=k
        assert count*q**(r+s)==h**k
        assert (r+s)**2>=4*k
    assert sum(counts.values())==h**k*comb(h,k)
    return dict(q=q,k=k,seeds=h**k,permutations=len(perms),
                observed_terms=len(counts),largest_count=max(counts.values()))


def sunflower_test():
    stats=Counter()
    for t in (2,3,4):
        for internal,arms,leaves in [(0,1,0),(1,1,0),(1,0,1),(1,2,0),(0,1,1)]:
            k=internal+arms+leaves
            # arms are shared left vertices attached to distinct private right
            # endpoints in every petal. Leaves are independent disjoint edges.
            core=[(i,i) for i in range(internal)]
            terms=[]
            for i in range(t):
                shift=internal+i*(arms+leaves)
                terms.append(core+[(internal+j,shift+j) for j in range(arms)]+
                             [(internal+arms+i*leaves+j,shift+arms+j) for j in range(leaves)])
            h=max(2+k,internal+t*(arms+leaves),internal+arms+t*leaves)
            def sat(mask,term):
                return all(((mask>>a)^(mask>>(h+b)))&1==0 for a,b in term)
            assert all(len(set(a for a,b in T))==k==len(set(b for a,b in T)) for T in terms)
            masks=range(1<<(2*h))
            errors=0
            hit=[0]*t
            for mask in masks:
                if mask.bit_count()&1:
                    vals=[sat(mask,T) for T in terms]
                    for i,p in enumerate(vals):
                        hit[i]+=p
                    errors+=sat(mask,core) and not any(vals)
                    stats['odd_colourings']+=1
            assert hit==[1<<(2*h-1-k)]*t
            assert Fraction(errors,1<<(2*h-1)) <= 2*(1-Fraction(1,2**k))**t
            stats['sunflowers']+=1
    return dict(stats)


def product_test():
    # Enumerate Boolean coverage matrices; use two independent y samples
    # with replacement and exact rational arithmetic.
    cases=0
    for rows,cols in [(2,3),(3,3),(3,4)]:
        for bits in range(1<<(rows*cols)):
            p=[sum((bits>>(i*cols+j))&1 for j in range(cols)) for i in range(rows)]
            joint=sum(all((bits>>(i*cols+j))&1 for j in js)
                      for js in product(range(cols),repeat=2) for i in range(rows))
            assert sum(p)**2<=rows*joint and sum(a*a for a in p)==joint
            cases+=1
    return cases


if __name__=='__main__':
    print(json.dumps(dict(lists=[list_test(*args) for args in
                        [(2,1),(2,2),(2,3),(2,4),(3,2),(3,3),(4,2),(4,3)]],
                        core=sunflower_test(),products=product_test()),
                     sort_keys=True,indent=2))
