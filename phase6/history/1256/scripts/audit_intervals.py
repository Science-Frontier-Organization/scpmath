"""Exact checks of interval exchange. Random parts use one explicit local seed."""
from itertools import product,combinations,permutations
from collections import Counter
from math import comb
from pathlib import Path
import sys,json,random
sys.path.insert(0,str(Path(__file__).resolve().parent))
from audit_semantic import price
from audit import closure
if not __debug__:
    raise SystemExit('enable assertions')
SEED=202612221254
rng=random.Random(SEED)


def graph_check(pred,seq,removed=frozenset()):
    ancestors=[]
    for i,p in enumerate(pred):
        ancestors.append(set().union(*({v}|ancestors[v] for v in p)))
    def intervals(w):
        V=set(w)-{None}-removed
        bd=set().union(*(set(pred[v]) for v in V))-V-removed
        kids=None
        if len(w)>1:
            t=len(w)//2
            kids=[intervals(w[:t]),intervals(w[t:])]
        return V,bd,kids
    tree=intervals(seq)
    def maxbd(x):
        return max([len(x[1])]+[maxbd(c) for c in x[2] or []])
    peak=moves=0
    P=set()
    def get(tree,v):
        nonlocal peak,moves
        if v in P:
            return
        V,bd,kids=tree
        assert v in V and (bd&ancestors[v])<=P
        saved=P.copy()
        if kids:
            cross=V&ancestors[v]&(kids[0][1]|kids[1][1])
            for s in sorted(cross)+[v]:
                get(next(x for x in kids if s in x[0]),s)
        else:
            assert (set(pred[v])-removed)<=P
            P.add(v)
            peak=max(peak,len(P))
            moves+=1
        assert saved<=P
        P.intersection_update(saved|{v})
        assert P==saved|{v}
    for v in sorted(tree[0]):
        get(tree,v)
        P.clear()
    r=maxbd(tree)
    assert peak<=1+(2*r+1)*(len(seq)-1).bit_length()
    return peak,moves,r


def all_graphs():
    s=Counter()
    for n in range(2,6):
        opts=[[x for k in range(min(v,2)+1) for x in combinations(range(v),k)]
              for v in range(n)]
        for pred in product(*opts):
            if set().union(*map(set,pred))!=set(range(n-1)):
                continue
            lo=price(pred,False)
            s['graphs']+=1
            for seq in permutations(range(n)):
                peak,moves,d=graph_check(pred,seq)
                assert peak>=lo
                s['permutations']+=1
                s['placements']+=moves
            for _ in range(25):
                seq=list(range(n))+rng.choices([None,*range(n)],k=rng.randrange(18))
                rng.shuffle(seq)
                peak,moves,d=graph_check(pred,seq)
                assert peak>=lo
                s['with_repeats']+=1
                cen=frozenset(rng.sample(range(n),rng.randrange(n)))
                peak,_,_=graph_check(pred,seq,cen)
                assert lo<=peak+len(cen)+2
                s['deleted']+=1
    return dict(s)


def tree_test():
    def word(v,h):
        if not h:
            return [v]
        u=word(v*2,h-1)+word(v*2+1,h-1)
        return u+[v]+u
    cnt=0
    for h in range(1,5):
        w=word(1,h)
        top=0
        for i in range(len(w)):
            A=set()
            B=set()
            for v in w[i:]:
                A.add(v)
                if v<2**h:
                    B.update((v*2,v*2+1))
                top=max(top,len(B-A))
                cnt+=1
        assert top==2
    return cnt


def intervals_gen():
    # 0 source. 1 fixed. 2,3 form L. 4 sink. Addresses disjoint by construction.
    parent=[(),(0,0),(0,1),(1,0),(2,3)]
    extra=range(2,7)
    n=8
    records=[]
    for u,v in permutations(extra,2):
        phi=(0,1,u,v,n-1)
        base={(phi[x],phi[y]):phi[j] for j,(x,y) in enumerate(parent[1:],1)}
        prod=tuple((x,y,v) for (x,y),v in base.items())
        missing=set(extra)-set(phi)
        for D in [*combinations(sorted(missing),0),*combinations(sorted(missing),1),
                  *combinations(sorted(missing),2)]:
            # All zero-output probes at inactive addresses of these foreign names.
            pool=[0,1,u,v,n-1,*D]
            no=tuple((x,y,0) for x,y in product(pool,repeat=2)
                     if (x,y) not in base)
            main=prod[:3]+no+prod[3:]
            seg=no+prod[3:]
            records.append((phi,set(D),main,seg))
    stats=Counter()
    for colors in product([0,2,3],repeat=len(extra)):
        color=dict(zip(extra,colors))
        group=[r for r in records if all(color[r[0][a]]==a for a in (2,3))
               and all(color[d]==0 for d in r[1])]
        # one selected route per assignment, cycle through the allowed probes
        if not group:
            continue
        by_phi={}
        for row in group:
            if row[0] not in by_phi or rng.randrange(2):
                by_phi[row[0]]=row
        pieces=[r[3] for r in by_phi.values()]
        assert len(set(pieces))==len(pieces)
        for psi,D,main,seg in by_phi.values():
            table={}
            for row in [main,*pieces]:
                for x,y,v in row:
                    assert table.setdefault((x,y),v)==v
            R=closure([(x,y,v) for (x,y),v in table.items()])
            assert R==set(psi)
            for phi,d,allQ,q in by_phi.values():
                diff=sum(a!=b for a,b in zip(psi,phi))
                assert len({x for a,b,c in q for x in (a,b)}-R)>=diff
                stats['different_pairs']+=int(diff>0)
            # Same exchange with signed relation tests. At zero answers every
            # possible output is negated. At producer addresses all other outputs
            # may be negated. Segment excludes all addresses producing L.
            pos=set()
            neg=set()
            for row in [main,*pieces]:
                for x,y,v in row:
                    if v:
                        pos.add((x,y,v))
                    neg.update((x,y,z) for z in range(n) if z==0 or z!=v)
            assert not (pos&neg)
            assert closure(pos)==R
            stats['mixed_tables']+=1
        stats['survivors']+=len(by_phi)
        stats['colorings']+=1
    return dict(stats)


def dag_test():
    # Root 4 needs values of 2,3. Inputs 2,3 use source values 0,1.
    stats=Counter()
    k=3
    all_choices=list(product(range(1,k+1),repeat=2))
    for bits in product([0,1],repeat=2*k):
        mark={(u,j):bits[(u-2)*k+j-1] for u in [2,3] for j in range(1,k+1)}
        rows={}
        for a,b in all_choices:
            if not mark[2,a] or not mark[3,b]:
                continue
            # Test every compatible inactive guess, including the invalid 0.
            C=[[0]+[j for j in range(1,k+1) if v==j or not mark[u,j]]
               for u,v in ((2,a),(3,b))]
            rows[a,b]=[(i,j,int(i==a and j==b)) for i,j in product(*C)]
        merged={}
        for key,qs in rows.items():
            for i,j,v in qs:
                assert merged.setdefault((i,j),v)==v
        assert {p for p,r in merged.items() if r}==set(rows)
        stats['coexisting_truths']+=len(rows)
        stats['queries']+=sum(map(len,rows.values()))
        stats['colorings']+=1
    return dict(stats)


if __name__=='__main__':
    print(json.dumps(dict(seed=SEED,pebble=all_graphs(),binary_counterexample=tree_test(),
                         tables=intervals_gen(),dag=dag_test()),indent=2,sort_keys=True))
