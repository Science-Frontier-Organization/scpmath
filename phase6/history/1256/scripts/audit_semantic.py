"""Independent finite tests for I, E, X, K, Z. Does not read the Lean proof."""
from itertools import permutations, product, combinations, chain
from collections import defaultdict, Counter
from math import comb, factorial
from random import Random
import sys, json
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import closure
SEED = 202612221108
rng = Random(SEED)
if not __debug__:
    raise SystemExit("assertions required")


def price(pred, white):
    """BFS by budget. A node is empty (0), black (1) or white (2)."""
    n = len(pred)
    for limit in range(1, n+1):
        start = (0,)*n
        seen, queue = {start}, [start]
        for c in queue:
            on = n-c.count(0)
            if c[-1] == 1 and (not white or on == 1):
                return limit
            for i, v in enumerate(c):
                ok = all(c[j] for j in pred[i])
                opts = ([0] if v == 1 or (v == 2 and ok) else
                        ([1]*int(ok) + [2]*int(white)) if v == 0 and on < limit else [])
                for w in opts:
                    nxt = c[:i]+(w,)+c[i+1:]
                    if nxt not in seen:
                        queue.append(nxt)
                        seen.add(nxt)
    raise AssertionError


def live(seq):
    after = frozenset()
    result = [after]
    for a,b,c in reversed(seq):
        after = (after-{c}) | {a,b}
        result.append(after)
    return result[::-1]


def attempts(table, suffix, image):
    out = set()
    for a,b,c in suffix:
        out.update({a,b}-image)
        if table.get((a,b),0) != c:
            break
    return out


def markers():
    # Unique producer tables with source 0 and sink m-1.
    totals = Counter()
    for pred in [ [(),(0,0),(0,1),(1,0),(2,3),(4,0)],
                  [(),(0,0),(1,1),(0,1),(2,3),(1,2),(4,5)] ]:
        m = len(pred)
        prod = [(*pred[i],i) for i in range(1,m)]
        assert len({s[:2] for s in prod}) == m-1
        p, bw = price(pred, False), price(pred, True)
        totals['max_black'] = max(totals['max_black'],p)
        totals['max_bw'] = max(totals['max_bw'],bw)
        for seq in permutations(prod):
            held = live(seq)
            d = max(len(u-{0}) for u in held)
            assert bw <= 2*d+3
            totals['arbitrary_orders'] += 1
            if held[0] <= {0}:
                assert max(map(len,held))+1 >= p
                totals['forward_orders'] += 1
        for _ in range(2500):
            seq = list(prod)+rng.choices(prod, k=rng.randrange(12))
            rng.shuffle(seq)
            assert bw <= 2*max(len(u-{0}) for u in live(seq))+3
            totals['orders_with_repetition'] += 1
        # Allow explicit non-production steps and vary the posting order.
        N = m+2
        valid = [seq for seq in permutations(prod) if live(seq)[0] <= {0}]
        for count in range(3):
            lookup = defaultdict(list)
            for ids in permutations(range(1,N-1),m-2):
                f = (0,)+ids+(N-1,)
                seq = rng.choice(valid) if count else tuple(prod)
                seq = list(seq)
                for _ in range(count):
                    seq.insert(-1,rng.choice(seq[:-1]))
                held = live(seq)
                l = p-2
                cut = rng.choice([i for i,u in enumerate(held) if len(u-{0}) >= l])
                actual = tuple(tuple(f[k] for k in step) for step in seq)
                L = frozenset(rng.sample(sorted(held[cut]-{0}), l))
                out = tuple((i,f[i]) for i in range(m) if i not in L)
                table = {(a,b):c for a,b,c in actual}
                state = frozenset(f[i] for i in held[cut])
                lookup[state,L,out].append((f,actual[:cut],actual[cut:],table))
                totals['injection_records'] += 1
            for (state,L,out), group in lookup.items():
                assert len(group) <= factorial(len(L))
                totals['same_record_max'] = max(totals['same_record_max'],len(group))
                for f,_,post,_ in group:
                    for g,pre,_,tg in group:
                        J = {f[i] for i in L if f[i] != g[i]}
                        if not J:
                            continue
                        checked = list(pre)
                        for a,b,c in post:
                            if {a,b}&J:
                                assert {a,b} <= closure(checked)
                                assert {a,b}&J <= {g[i] for i in L}
                                totals['nonidentical_splices'] += 1
                                break
                            assert c not in J and tg.get((a,b),0) == c
                            checked.append((a,b,c))
                        else:
                            raise AssertionError
    assert totals['nonidentical_splices'] > 0
    return dict(totals)


def leakage():
    # Arbitrary orders, with spurious 0 answers and stops on mismatches.
    m,N = 6,9
    prod = [(0,0,1),(0,1,2),(1,0,3),(2,3,4),(4,0,5)]
    stats = Counter()
    for bucket_count in (1,2,8,24):
        families = defaultdict(list)
        for ids in permutations(range(1,N-1),m-2):
            f = (0,)+ids+(N-1,)
            image = set(f)
            seq = prod+rng.choices(prod,k=rng.randrange(5))
            rng.shuffle(seq)
            active = live(seq)
            cut = rng.choice([i for i,s in enumerate(active) if len(s-{0}) >= 2])
            L = frozenset(rng.sample(sorted(active[cut]-{0}),2))
            suffix = [tuple(f[i] for i in step) for step in seq[cut:]]
            table = {(f[a],f[b]):f[c] for a,b,c in prod}
            for _ in range(rng.randrange(6)):
                a,b = rng.randrange(N),rng.randrange(N)
                if (a,b) not in table:
                    suffix.insert(rng.randrange(len(suffix)+1),(a,b,0))
            state = rng.randrange(bucket_count)
            families[state].append((f,L,table,suffix))
            stats['injections'] += 1
        for batch in families.values():
            occ = Counter()
            for f,L,table,suffix in batch:
                image = set(f)
                absent = set().union(*(attempts(table,other[-1],image) for other in batch))
                out = tuple((i,f[i]) for i in range(m) if i not in L)
                for r in range(len(absent),N-m+1):
                    occ[L,out,r] += 1
                stats['ordered_pairs'] += len(batch)
            for (L,_,r),num in occ.items():
                assert num <= factorial(len(L))*comb(len(L)+r,len(L))
                stats['families_under_test'] += 1
    # A family attaining the E4 bound for every 0<=r<=3 and l<=4.
    for l in range(1,5):
        for r in range(4):
            universe = set(range(1,l+r+1))
            records = list(permutations(sorted(universe),l))
            assert len(records) == factorial(l)*comb(l+r,l)
            for ext in records:
                assert len(universe-set(ext)) == r
                stats['tight_combinatorial_records'] += 1
    return dict(stats)


def labels(dag, q):
    return [list(product(*[range(q) if p >= 0 else [-1] for p in parents]))
            for parents in dag]


def positions(length, trials):
    if (1<<length) <= trials:
        return range(1<<length)
    return chain([0,(1<<length)-1],(rng.getrandbits(length) for _ in range(trials)))


def address(dag,q,stats):
    # Z3 code independent of Z4; always build all off-path answers.
    m = len(dag)
    root, final, z = 0, 'N', 'z'
    x = lambda v,b: ('x',v,b) if v >= 0 else root
    c = lambda u: ('a',u)
    t = lambda u,b,j: ('t',u,b,j)
    f,slots = {},{}
    def fix(a,b,v):
        assert (a,b) not in f and (a,b) not in slots
        f[a,b]=v
    def opt(a,b,v,w):
        assert v != w and (a,b) not in f and (a,b) not in slots
        slots[a,b]=(v,w)
    combos = labels(dag,q)
    for u,(v,w) in enumerate(dag):
        fix(c(u-1) if u else 0,0,c(u))
        for b in sorted({b for b,_ in combos[u]}):
            fix(x(v,b),c(u),t(u,b,0))
        for b,r in combos[u]:
            for j in range(q-1):
                opt(t(u,b,j),x(w,r),x(u,j),x(u,q-1) if j==q-2 else t(u,b,j+1))
    for d in range(q):
        fix(x(m-1,d),root,z)
    opt(z,root,final,root)
    fixed = [(a,b,d) for (a,b),d in f.items()]
    # Default result 0 cannot add any new element.
    for mask in positions(len(slots),4000):
        rules = [(a,b,pair[(mask>>i)&1]) for i,((a,b),pair) in enumerate(slots.items())]
        st = closure(fixed+rules)
        assert z in st and (final in st) == (rules[-1][-1]==final)
        for u in range(m):
            assert sum(x(u,d) in st for d in range(q))==1
        stats['Z3_instances'] += 1
    # Z4: every free bit distinct, paired independent switches included.
    h = 'unlock'
    atom = lambda u,b,r,d: ('row',u,b,r,d)
    fix4 = [(x(m-1,d),)*2+(z,) for d in range(q)]
    free = []
    gates = [h]
    for u,(v,w) in enumerate(dag):
        for d in range(q):
            fix4.append((h,h,x(u,d)))
        for b,r in combos[u]:
            row = ('ok',u,b,r)
            gates.append(row)
            for d in range(q):
                name = atom(u,b,r,d)
                free.append((x(v,b),x(w,r),name))
                fix4.extend([(name,name,x(u,d)),(name,name,row)])
    partial = gates[0]
    for i,gate in enumerate(gates[1:],1):
        nxt = ('and',i) if i+1<len(gates) else final
        fix4.append((partial,gate,nxt))
        partial = nxt
    assert len(set(free+fix4)) == len(free+fix4)
    for mask in positions(len(free),5500):
        rules = [rule for i,rule in enumerate(free) if (mask>>i)&1]
        pref = closure(fix4+rules)
        all_rows = all((mask>>i)&((1<<q)-1) for i in range(0,len(free),q))
        assert final not in pref and h not in pref
        assert (final in closure(fix4+rules+[(z,root,h)])) == all_rows
        stats['Z4_instances'] += 2
    for word in product(range(q), repeat=m):
        rules = [(a,b,o) for a,b,o in free if word[o[1]] == o[4]]
        st = closure(fix4+rules)
        assert z in st and final not in st
        assert {a for a in st if isinstance(a,tuple) and a[0]=='x'} == {x(u,d) for u,d in enumerate(word)}
        assert final in closure(fix4+rules+[(z,root,h)])
        for i in range(len(rules)):
            assert final not in closure(fix4+rules[:i]+rules[i+1:]+[(z,root,h)])
            stats['Z4_prime_bit_deletions'] += 1


def separation(dag, stats):
    # X2-X4. Run the Boolean independent restriction. One-hot flags also
    # implement the two-valued table on exactly the same main cell addresses.
    m = len(dag)
    x = lambda v,b: ('x',v,b) if v >= 0 else 0
    y = lambda u,d: ('y',u,d)
    p = lambda u,d: ('p',u,d)
    flags = [(0,0,p(u,d)) for u in range(m) for d in range(2)]
    fixed = [(p(u,0),p(u,1),'N') for u in range(m)]
    gates = []
    for u,(v,w) in enumerate(dag):
        for d in range(2):
            for b in (range(2) if v >= 0 else [-1]):
                gates.append((p(u,d),x(v,b),y(u,d)))
            for r in (range(2) if w >= 0 else [-1]):
                gates.append((y(u,d),x(w,r),x(u,d)))
    gates += [(x(m-1,d),0,'N') for d in range(2)]
    assert len({(a,b) for a,b,_ in gates})==len(gates)
    # All flags originate in already available constants, collapsed here to 0.
    for mask in positions(len(flags+gates),8000):
        true = {e for i,e in enumerate(flags+gates) if mask>>i&1}
        letter = [mask>>(2*i)&3 for i in range(m)]
        expected = 3 in letter
        if not expected and 0 not in letter:
            d = [j-1 for j in letter]+[-1]
            main = {(x(m-1,d[m-1]),0,'N')}
            for u,(v,w) in enumerate(dag):
                main.update([(p(u,d[u]),x(v,d[v]),y(u,d[u])),
                             (y(u,d[u]),x(w,d[w]),x(u,d[u]))])
            expected = main <= true
            assert ('N' in closure(true)) == expected
            stats['X_table_cases'] += 1
        assert ('N' in closure(set(fixed)|true)) == expected
        stats['X_boolean_cases'] += 1


def simpler():
    stats = Counter()
    for dag in [ [(-1,-1)], [(-1,-1),(0,-1)],
                 [(-1,-1),(-1,-1),(0,1)],
                 [(-1,-1),(0,-1),(0,-1),(1,2)] ]:
        for q in (2,3,4):
            address(dag,q,stats)
        separation(dag,stats)
    return dict(stats)


if __name__ == '__main__':
    print(json.dumps(dict(seed=SEED,marking=markers(),experiments=leakage(),
                          restrictions=simpler()),indent=2,sort_keys=True))
