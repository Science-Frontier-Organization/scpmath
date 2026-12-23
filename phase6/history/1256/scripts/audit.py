"""Finite independent checks for Phase 6B. Run with python -I -B scripts/audit.py."""
import sys, json, hashlib
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
from random import Random
sys.path.insert(0, str(Path(__file__).resolve().parent))
import samplers as sam

SEED = 612222026
rng = Random(SEED)
if not __debug__:
    raise SystemExit("assertions required")


def subsets(n):
    for bits in product((0,1), repeat=n):
        yield {i for i, a in enumerate(bits) if a}


def closure(rules):
    """Queue all new facts and use distinct antecedent sets."""
    waiting = defaultdict(list)
    for i,j,k in set(rules):
        waiting[i].append((j,k))
        if i != j:
            waiting[j].append((i,k))
    done, queue = {0}, deque([0])
    while queue:
        v = queue.popleft()
        for u,w in waiting[v]:
            if u in done and w not in done:
                queue.append(w)
                done.add(w)
    return done


def small_closure(n, edges):
    """Intersection over closed supersets of the source, independent of queue."""
    return set.intersection(*(s for s in subsets(n) if 0 in s and
        all(i not in s or j not in s or k in s for i,j,k in edges)))


def clone():
    tests = yes = 0
    for m,t,reps in [(2,1,256),(3,2,1400),(5,3,700)]:
        atom = list(range(m))
        def label(i,p,j):
            return m + (3*i+j)*t+p
        original = list(product(atom,repeat=3))
        fixed = [(i,i,label(i,p,j)) for i,p,j in product(atom,range(t),range(2))]
        fixed += [(label(i,p,2),)*2+(i,) for i,p in product(atom,range(t))]
        for rep in range(reps):
            base, big = set(), list(fixed)
            density = rng.choice((0, 0.06, 0.2, 0.65, 1))
            for slot,(i,j,k) in enumerate(original):
                if ((rep>>slot)&1 if t==1 else rng.random()<density):
                    base.add((i,j,k))
                    for h in rng.sample(range(t**3),rng.randint(1,t**3)):
                        big.append((label(i,h//(t*t),0),label(j,(h//t)%t,1),label(k,h%t,2)))
            c = small_closure(m,base)
            assert closure(big) & set(atom) == c == closure(base)
            tests += 1
            yes += m-1 in c
    return dict(cases=tests, yes=yes)


def pack():
    tests = yes = 0
    for b in range(1,5):
        for rep in range(40):
            s = rng.randrange(1,10)
            g = [(rng.choice(['and','or']),rng.randrange(i),rng.randrange(i)) for i in range(b,b+s)]
            N = rng.randint(70,125)
            fixed = list(sam.fixed(N,b,s,g))
            assert len(set(fixed)) == len(fixed)
            t,u = sam.widths(N,b,s)
            assert 1+2*t+b*u+b+s<=N-1
            for active in subsets(b):
                values = [i in active for i in range(b)]
                for op,x,y in g:
                    values.append((values[x] and values[y]) if op=='and' else (values[x] or values[y]))
                rules = set(fixed)
                for _ in range(1 + rep%3):
                    ext = set(sam.free(N,b,s,active,rng))
                    assert len(ext)==len(active) and not ext.intersection(fixed)
                    rules.update(ext)
                large = closure(rules)
                assert (N-1 in large)==values[-1]
                start = 1+2*t+b*u
                assert values == [i+start in large for i in range(b+s)]
                tests += 1
                yes += values[-1]
    return dict(cases=tests, yes=yes)


def evaluate(b,g,ones):
    val = [i in ones for i in range(b)]
    for op,x,y in g:
        val.append((val[x] and val[y]) if op=='and' else (val[x] or val[y]))
    return val[-1]


def gp():
    # A diamond with sharing, evaluated independently of any GP asymptotics.
    parents = [(),(0,),(0,),(1,2)]
    k = 4
    b,s = sam.layout(parents,k)
    gates = list(sam.gates(parents,k))
    assert len(gates)==s
    labelings = list(product(range(k),repeat=4))
    yes, no = {}, {}
    for a in labelings:
        ones=set(sam.tables(parents,a,k))
        assert evaluate(b,gates,ones)
        assert all(not evaluate(b,gates,ones-{x}) for x in ones)
        yes[a] = ones
    for beta in labelings:
        def true(v,a):
            return (a+beta[v])%4>=2
        zeros=set()
        offset=0
        for v,row in enumerate(parents):
            for digits in product(range(k),repeat=len(row)+1):
                if (all(true(p,d) for p,d in zip(row,digits)) and not true(v,digits[-1])):
                    zeros.add(offset+sam.encode(digits,k))
            offset+=k**(len(row)+1)
        zeros.update(offset+c for c in range(k) if true(3,c))
        assert not evaluate(b,gates,set(range(b))-zeros)
        no[beta] = zeros
    pairs=0
    for a,P in yes.items():
        for beta,Q in no.items():
            t = [(x+y)%4>=2 for x,y in zip(a,beta)]
            failed=sum(1 for v,row in enumerate(parents) if all(t[p] for p in row) and not t[v])+t[3]
            assert len(P&Q)==failed>0
            pairs+=1
    graph = sam.torus(3)
    b1,s1=sam.layout(graph)
    N = 8*(b1+s1+2)
    sample=list(sam.packed_ones(N,3,rng,selected_only=True))
    assert len(sample)==len(set(sample))==len(graph)+1
    assert all(0 < x < N-1 for e in sample for x in e)
    return dict(kw_pairs=pairs,diamond_bits=b,diamond_gates=s,torus_r3=dict(nodes=len(graph),
        table_bits=b1,gates=s1,N=N,selected_rules=len(sample),
        selected_digest=hashlib.sha256(repr(sample).encode()).hexdigest()))


def projections():
    # ALL signed walk supports compatible with the small sparse inputs,
    # not only the paths produced by one canonical program.
    n = D = 3
    conditional = tests = 0
    for x in subsets(n):
        zero = sorted(set(range(n))-x)
        for active in product(range(D),repeat=len(x)):
            known = dict(zip(sorted(x),active))
            for neg in subsets(n*D):
                if any(i*D+c in neg for i,c in known.items()):
                    continue
                weights=[sum(i*D+c in neg for c in range(D)) for i in zero]
                ways=Counter()
                for hidden in product(range(D),repeat=len(zero)):
                    J=known|dict(zip(zero,hidden))
                    Z={i for i in range(n) if i*D+J[i] in neg}
                    assert not (Z & x)
                    ways[len(Z)]+=1
                    tests+=1
                count=D**len(zero)
                assert sum(h*v for h,v in ways.items())*D==sum(weights)*count
                k=1
                for w in weights:
                    k*=D-w
                assert ways[0]==k
                for q in range(n+1):
                    if 2*sum(weights)<=D*(q+1):
                        assert 2*sum(ways[h] for h in range(q+1)) >= count
                conditional+=1
    # Explicit cyclic program with contradictory walks and repeated tests.
    # signed edges numbered from 1, constant true labelled 0
    def reach(edges, x):
        live = [(u,u,v) for u,v,z in edges if not z or ((abs(z)-1 in x)==(z>0))]
        return 4 in closure(live)
    programs=branches=0
    for _ in range(300):
        edges=[(rng.randrange(5),rng.randrange(5),rng.randrange(-6,7)) for _ in range(22)]
        chosen=list(product(range(2),repeat=3))
        base = [frozenset(s) for s in subsets(3)]
        def lift(x,J):
            return {2*i+J[i] for i in x}
        # Least monotone majorant of all sparse acceptance.
        accept=[x for x in base if any(reach(edges,lift(x,J)) for J in chosen)]
        for J in chosen:
            for Z in base:
                clean=[]
                for a,b,z in edges:
                    if z==0:
                        clean.append((a,b,z))
                        continue
                    i,j=divmod(abs(z)-1,2)
                    if j!=J[i] or i in Z:
                        if z<0:
                            clean.append((a,b,0))
                    elif z>0:
                        clean.append((a,b,i+1))
                for x in base:
                    if reach(clean,x):
                        assert reach(edges,lift(x-Z,J)) and any(y<=x for y in accept)
                    branches+=1
        programs+=1
    return dict(supports=conditional,hidden_tests=tests,graphs=programs,branch_tests=branches)


def odd(n,edges):
    # Direct cut definition. Includes isolated odd sets as witnesses.
    return all(not len(u)%2 or any((a in u)!=(b in u) for a,b in edges) for u in subsets(n))


def by_bfs(n,edges):
    left=set(range(n))
    while left:
        block={left.pop()}
        todo=list(block)
        while todo:
            v=todo.pop()
            for a,b in edges:
                if a!=v and b!=v:
                    continue
                w=b if a==v else a
                if w in left:
                    block.add(w);left.remove(w);todo.append(w)
        if len(block)%2:
            return False
    return True


def odd_check():
    tests=0
    for m in (2,3):
        base=list(product(range(m),range(m,2*m)))
        for mask in subsets(m*m):
            small=[base[i] for i in mask]
            bit=odd(2*m,small)
            assert by_bfs(2*m,small)==bit
            for size in (3,5):
                edges=[(v*size+i,v*size+i+1) for v in range(2*m) for i in range(size-1)]
                # Alternating paths. Take all legal cross pairs with same local parity.
                for a,b in small:
                    block=[(a*size+i,b*size+j) for i,j in product(range(size),repeat=2) if i%2==j%2]
                    assert len(block)==((size+1)//2)**2+(size//2)**2
                    edges+=rng.sample(block,rng.randint(1,len(block)))
                n=2*m*size
                edges.append((n,n+1))
                assert by_bfs(n+2,edges)==bit
                tests+=1
    # Verify exact random restriction counts with all orientations.
    n,m=4,2
    counts=Counter()
    U=range(2*n)
    for left in combinations(U,m):
        for right in combinations(sorted(set(U)-set(left)),m):
            rem=sorted(set(U)-set(left)-set(right))
            for r in permutations(right):
                for j in range(1,len(rem)):
                    a,b=rem[0],rem[j]
                    c,d=sorted(set(rem)-{a,b})
                    M=tuple(sorted(tuple(sorted(e)) for e in [*zip(left,r),(a,b),(c,d)]))
                    counts[M]+=1
    assert len(counts)==factorial(2*n)//(2**n*factorial(n))
    assert set(counts.values())=={comb(n,m)*2**m}
    return dict(lifts=tests,full_matchings=len(counts),restrictions_per_matching=next(iter(counts.values())))


def independent_sets():
    # Check the stronger exact product version of the avoidance estimate
    # on every simple conflict graph on 6 vertices, by number of edges.
    n,m=6,3
    edges=list(combinations(range(n),2))
    groups=list(combinations(range(n),m))
    masks=[sum(1<<i for i,(a,b) in enumerate(edges) if a in g and b in g) for g in groups]
    mincount=[len(groups)]*(len(edges)+1)
    for G in range(1<<len(edges)):
        count=sum(not G&mask for mask in masks)
        e=G.bit_count()
        mincount[e]=min(mincount[e],count)
    p=Fraction(3*m,2*n)
    lower=sum(comb(n,i)*p**i*(1-p)**(n-i) for i in range(m))
    for e,c in enumerate(mincount):
        assert Fraction(c,len(groups))>=(1-p*p)**e-lower
    return dict(graphs=1<<len(edges),min_independent_triples_by_size=mincount)


def cuts():
    # Check the balanced-cut padding argument on every unlabelled-bit input for k=4.
    k=4
    edges=list(combinations(range(k),2))
    tests=0
    for deleted in subsets(len(edges)):
        rules=[(u,u,v) for j,(a,b) in enumerate(edges) if j not in deleted for u,v in ((a,b),(b,a))]
        yes=1 not in closure(rules)
        cuts=[{0,*L} for L in combinations(range(2,2*k),k-1)]
        assert yes==any(all(j in deleted or ((a in C)==(b in C)) for j,(a,b) in enumerate(edges)) for C in cuts)
        tests+=1
    return dict(padded_inputs=tests)


if __name__=='__main__':
    print(json.dumps(dict(seed=SEED,clone=clone(),pack=pack(),gp=gp(),projection=projections(),
        odd=odd_check(),avoid=independent_sets(),cuts=cuts()),indent=2,sort_keys=True))
