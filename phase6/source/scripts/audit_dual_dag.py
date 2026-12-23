"""Independent dual DAG coefficient tests. No precomputed lattice is used."""
import json
from itertools import combinations,product
from random import Random

def all_coeff(a,b,E):
    G=[(0,j+1) for j in range(a)]+[(1+a+j,a+b+1) for j in range(b)]
    G.extend((1+i,1+a+j) for i,j in E)
    # List arcs topologically for evaluation.
    order=sorted(range(len(G)),key=lambda i:G[i])
    def rejects(d):
        z=1
        for k in order:
            i,j=G[k]
            if z>>i&1 and not (d>>k)&1:z|=1<<j
        return int(not (z>>(a+b+1)))
    c=[rejects(u) for u in range(1<<len(G))]
    for j in range(len(G)):
        for u in range(len(c)):
            if u>>j&1:c[u]-=c[u^(1<<j)]
    return c

def test_half(a,b,E):
    edges=[(1<<i)|(1<<(a+j)) for i,j in E]
    I=[i for i in range(1<<(a+b)) if not any(e&i==e for e in edges)]
    full=(1<<(a+b))-1
    c=all_coeff(a,b,E)
    for d in range(1<<(a+b)):
        J=full^d
        assert c[d]==sum((-1)**((i^J).bit_count()) for i in I if i&J==J)
    return c

def direct():
    e6=[(i,j) for i in range(3) for j in range(3) if i!=j]
    ct=test_half(3,3,e6)
    assert ct[63]==2
    mu={0:1}
    for t in range(1,64):
        if ct[t]:
            mu[t]=-sum(mu[a] for a in mu if a&t==a)
            assert mu[t]==-ct[t]
    assert mu[63]==-2
    tree=[(0,0),(0,1),(0,2),(1,0),(1,3),(2,1),(3,2)]
    lt=test_half(4,4,tree)
    X,Y=0b01100011,0b11110000
    Z=X|Y
    assert lt[X]==lt[Y]==1 and not lt[Z]
    assert lt[Z|4]==lt[Z|8]==1 and (Z|4)&(Z|8)==Z
    return dict(cycle_coefficient=ct[63],cycle_mobius=mu[63],cycle_interval=len(mu),
                cycle_truth_table=len(ct),tree_truth_table=len(lt),
                tree_values=[lt[q] for q in [X,Y,Z,Z|4,Z|8]],
                nonzero_counts=[sum(v!=0 for v in c) for c in (ct,lt)])

def alternate(n,cs,selector):
    a=3*n
    mask=lambda t:1<<(3*(abs(t)-1)+int(t<0))
    pos=[sum(mask(t) for t in sorted(set(C))) for C in cs]
    pos.extend(q<<(3*j) for j in range(n) for q in [3,5,6])
    if selector:
        l,r=1<<a,2<<a
        pos.extend([l|r,l|1,r|1])
        a+=2
    return sum((-1)**v.bit_count() for v in range(1<<a) if all(C&v for C in pos))

def verifier(g):
    trials=0
    for n in range(1,5):
        for _ in range(26):
            cs=[{g.choice([1,-1])*g.randint(1,n) for _ in range(g.randint(1,3))} for _ in range(g.randrange(8))]
            for signed in (False,True):
                wx=0
                for x in product((0,1),repeat=n):
                    if all(any(x[abs(j)-1]==int(j>0) for j in C) for C in cs):
                        wx+=-1 if signed and x[0] else 1
                assert wx==alternate(n,cs,signed)
                trials+=1
    return trials

if __name__=='__main__':
    seed=202612222219
    print(json.dumps(dict(seed=seed,examples=direct(),signed_cnf=verifier(Random(seed))),
                     sort_keys=True,indent=2))
