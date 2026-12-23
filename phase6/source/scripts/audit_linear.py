"""Checks for L1-L7 and T1-T7, no third-party packages.  2026-12-22."""
import sys, json
from itertools import product, combinations, permutations, combinations_with_replacement
from collections import Counter, defaultdict, deque
from math import factorial, comb, isqrt
from pathlib import Path
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parent))
import samplers as sam
from audit import closure
SEED = 1222202609
rng = Random(SEED)
if not __debug__:
    raise SystemExit("assertions must be on")


def bits(mask, length):
    return [i for i in range(length) if mask >> i & 1]


def shattering():
    checked = 0
    eq = 0
    for k,n in [(2,4),(3,2),(4,2),(5,1)]:
        words = list(product(range(k),repeat=n))
        fibres = []
        for s in range(1<<n):
            js = bits(s,n)
            groups = defaultdict(int)
            for i,w in enumerate(words):
                groups[tuple(w[j] for j in js)] |= 1<<i
            fibres.append((list(groups.values()), (k-1)**(n-len(js))))
        for F in range(1<<len(words)):
            weight = sum(a for gs,a in fibres if all(g&F for g in gs))
            assert F.bit_count() <= weight
            eq += (F.bit_count()==weight)
            checked += 1
    return dict(families=checked,equalities=eq)


def parts(n, edges):
    adj = [set() for _ in range(n)]
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    unseen = set(range(n))
    result = []
    while unseen:
        s = unseen.pop()
        comp = {s}
        todo = [s]
        while todo:
            at = todo.pop()
            more = adj[at] & unseen
            unseen.difference_update(more)
            comp.update(more)
            todo.extend(more)
        result.append(comp)
    return result


def check_cuts():
    all_cases = 0
    all_cuts = 0
    packed = 0
    for m in (1,2,3):
        possible = list(combinations(range(1,m+1),2))
        for j in range(1<<len(possible)):
            E = sam.hub_edges(m,[possible[i] for i in bits(j,len(possible))])
            s,t=0,m+1
            rows = sam.cut_circuit(m,E)
            masks = [sum(1<<i for i in sam.cut_active(a,E)) for a in product(range(2),repeat=m)]
            assert len(set(masks))==2**m
            assert not any(a&b==a for a in masks for b in masks if a!=b)
            all_cuts += len(masks)
            for y in range(1<<len(E)):
                Y = set(bits(y,len(E)))
                resp = not any({s,t}<=part for part in parts(m+2,[e for i,e in enumerate(E) if i not in Y]))
                assert resp == any(c&y==c for c in masks)
                values = [i in Y for i in range(len(E))]
                for op,u,v in rows:
                    values.append((values[u] and values[v]) if op=='and' else (values[u] or values[v]))
                assert values[-1]==resp
                all_cases += 1
                if m<=2 or rng.randrange(37)==0:
                    b,r = len(E),len(rows)
                    N = max(4*(b+r+2),8*b)
                    rules = list(sam.fixed(N,b,r,rows))+list(sam.free(N,b,r,Y,rng))
                    assert len(rules)==len(set(rules))
                    assert ((N-1 in closure(rules))==resp)
                    packed += 1
    dyadic = {}
    for N in [128,1024,10000,50000,200000]:
        m,E = sam.select_linear(N)
        rows = sam.cut_circuit(m,E)
        sample = list(sam.linear_relgen_sample(N,rng))
        assert len(sample)==len(set(sample))
        assert N-1 in closure(sample)
        assert all(0<=x<N for e in sample for x in e)
        dyadic[N] = dict(m=m,b=len(E),s=len(rows),ones=len(sample))
    assert ((1+5*2**0.5/8)/2)**64 < 1/20
    return dict(deletions=all_cases,distinct_minimum_cuts=all_cuts,packed=packed,samples=dyadic)


def odd(n,E):
    return all(len(c)%2==0 for c in parts(n,E))


def matching(n,E,left):
    """Find a saturating matching by augmenting paths; independent of proof."""
    nbr = defaultdict(set)
    for a,b in E:
        if a not in left:
            a,b=b,a
        assert a in left and b not in left
        nbr[a].add(b)
    mat = {}
    def path(a,seen):
        for b in nbr[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in mat or path(mat[b],seen):
                mat[b] = a
                return True
        return False
    if n!=2*len(left) or not all(path(a,set()) for a in sorted(left)):
        return None
    return [(a,b) for b,a in mat.items()]


def expand(h):
    """All degree-3 paths T, then randomly replace edges by odd paths."""
    n = 2*h
    l = 2*h-1
    base = [(i,h+j) for i in range(h) for j in range(h)]
    outer = [(a*l+2*(b-h), b*l+2*a, j) for j,(a,b) in enumerate(base)]
    inside = [(v*l+i,v*l+i+1,None) for v in range(n) for i in range(l-1)]
    size = n*l
    col = {v*l+i:((v>=h)^(i%2)) for v in range(n) for i in range(l)}
    E = []
    for a,b,var in outer+inside:
        assert col[a]!=col[b]
        prev = a
        for _ in range(2*rng.randrange(4)):
            col[size] = 1-col[prev]
            E.append((prev,size,var))
            prev,var,size = size,None,size+1
        E.append((prev,b,var))
    assert max(Counter(u for e in E for u in e[:2]).values())<=3
    return size,{i for i in col if col[i]==0},E,base


def shift(p,t,q):
    return tuple((x+y)%q for x,y in zip(p,t))


def difference(p,t,q):
    return tuple((x-y)%q for x,y in zip(p,t))


def port_proof():
    total = 0
    for q in (2,3,4):
        slots = list(product(range(q),repeat=3))
        labels = [t for t in slots if 0 in t]
        assert len(labels)==q**3-(q-1)**3
        for t in labels:
            assert len({shift(x,t,q) for x in slots})==len(slots)
        for a,b,c in combinations_with_replacement(slots,3):
            p = a[0],b[1],c[2]
            assert all(0 in difference(z,p,q) for z in (a,b,c))
            total += 1
    q,C=10**10,10000
    d,K=q**3,q**3-(q-1)**3
    assert d>30000*C*K
    return dict(triples=total,degree_ratio_floor=d//K)


def port_lift(n,left,T,mat):
    """Use q=2 and fill extra slots with adversarial connections/unused loops."""
    q = 2
    I = list(product(range(q),repeat=3))
    d = len(I)
    H = [set() for _ in range(n+4)]
    for a,b,_ in T:
        H[a].add(b)
        H[b].add(a)
    F = [set(row) for row in H]
    for _ in range(n):
        a,b = rng.sample(range(n+4),2)
        if max(len(H[a]),len(H[b]))<d:
            H[a].add(b)
            H[b].add(a)
    slots = [dict(zip(sorted(H[u]), rng.sample(I,len(H[u])))) for u in range(n+4)]
    point = {}
    for v in range(n):
        a,b,c = ([slots[v][w] for w in sorted(F[v])]*3)[:3]
        point[v]=(a[0],b[1],c[2])
    def port(v,p,leftside):
        return (v*d+I.index(p))*2+int(not leftside)
    chosen = {v:port(v,point[v],v in left) for v in range(n)}
    labels = {v:rng.choice([t for t in I if 0 in t]) for v in range(n,n+4)}
    for a,b in mat:
        for v,w in [(a,b),(b,a)]:
            labels[v] = difference(slots[v][w],point[v],q)
            assert 0 in labels[v]
    # Construct the full template by looking up the right partner of each left port.
    actual = {}
    for v,Tv in enumerate(slots):
        inverse = {i:w for w,i in Tv.items()}
        for p in I:
            j = shift(p,labels[v],q)
            w = inverse.get(j,v)
            r = difference(slots[w][v],labels[w],q) if w!=v else p
            actual[port(v,p,True)] = port(w,r,False)
    assert len(set(actual.values()))==(n+4)*d==len(actual)
    assert all(actual[chosen[a]]==chosen[b] for a,b in mat)
    Q=set(chosen.values())
    assert not any((a in Q)!=(b in Q) for a,b in actual.items())


def check_subdivisions():
    trials=pm=lift=0
    for h in (1,2,3):
        for _ in range(15):
            n,left,T,E = expand(h)
            for mask in range(1<<len(E)):
                Y = set(bits(mask,len(E)))
                small = [E[i] for i in Y]
                big = [(a,b) for a,b,j in T if j is None or j in Y]
                assert odd(2*h,small)==odd(n,big)
                trials+=1
                if len(Y)==h and len({z for e in small for z in e})==2*h:
                    pm+=1
                    mat = matching(n,big,left)
                    assert mat is not None
                    port_lift(n,left,T,mat)
                    lift+=1
    return dict(subdivision_inputs=trials,matched=pm,successful_port_lifts=lift)


def check_hidden():
    """Count conditional sampling fibres independently.  No randomness here."""
    totals = []
    for bip in (False,True):
        n = 4
        E = list(product(range(n),range(n,2*n))) if bip else list(combinations(range(2*n),2))
        T0 = [(i,n+i) for i in range(n)]
        T1 = [(i,n+(i+1)%n) for i in range(n)]
        R = set(T0+T1+[(0,n+2)])
        count, freq = Counter(), defaultdict(Counter)
        group = (tuple(a+b) for a in permutations(range(n)) for b in permutations(range(n,2*n))) if bip else permutations(range(2*n))
        for g in group:
            Ed = {e:tuple(sorted((g[e[0]],g[e[1]]))) for e in R}
            for T in [T0,T1,T1]:
                X = tuple(sorted(Ed[e] for e in T))
                count[X]+=1
                freq[X].update(Ed.values())
        assert len(set(count.values()))==1
        for x,num in count.items():
            for e in E:
                if e in x:
                    assert freq[x][e]==num
                else:
                    assert freq[x][e]*(len(E)-n)==num*(len(R)-n)
        totals.append(dict(bipartite=bip,conditioned_matchings=len(count),samples=sum(count.values())))
    return totals


if __name__ == '__main__':
    print(json.dumps(dict(seed=SEED,weighted_shatter=shattering(),cut=check_cuts(),
                          translation=port_proof(),subdivision=check_subdivisions(),
                          hidden=check_hidden()),sort_keys=True,indent=2))
