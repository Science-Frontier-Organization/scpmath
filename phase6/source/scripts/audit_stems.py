"""Small exhaustive checks for Sm. All random trials use the seed below."""
from itertools import product, combinations
from math import comb, ceil, log2
from fractions import Fraction
from random import Random
import json

SEED = 202612221758


def membership():
    runs = 0
    for p in range(1, 7):
        for colors in product("ABX", repeat=p):
            for mask in range(1, 1 << p):
                a, b, c = [sum((mask >> i) & 1 for i in range(p) if colors[i] == col)
                           for col in "ABX"]
                for ell in range(1, p+1):
                    in_b = (a == 0 and c == 0)
                    bad = (in_b and mask.bit_count() != ell) or (
                            b == ell and a > 0 and c == 0)
                    # Decoder only knows b, c, ell and one exception bit.
                    got = (c == 0 and b != 0 and bad == (b != ell))
                    assert got == in_b
                    runs += 1
    return runs


def dominant():
    tested = 0
    for k in (2, 3, 4):
        h = (2*k-1).bit_length()
        g, L = 512*h, 16*k*k*512*h
        assert L <= 2**(8*h)
        for freq in product(range(4), repeat=6):
            n = sum(freq)
            if not n or sum(t*w for t, w in enumerate(freq, 1)) > k*n:
                continue
            def winner(a):
                # powers of two by bit shifts. Indices zero through five
                # represent multiplicities one through six.
                v = [w << (a*(5-j)) for j,w in enumerate(freq)]
                return [i+1 for i,d in enumerate(v) if d == max(v)]
            for j in range(2*k):
                lo = g+(2*g+1)*j
                left = winner(lo)
                if left != winner(lo+2*g) or len(left) != 1:
                    continue
                ell = left[0]
                a = lo+g
                assert a <= 6*k*g and ell <= 2*k
                u = freq[ell-1] << (a*(6-ell))
                for t,w in enumerate(freq,1):
                    assert (w << (a*(6-t)+g*abs(t-ell))) <= u
                assert (freq[ell-1] << (L-ell*a)) >= n
                break
            else:
                raise AssertionError(freq)
            tested += 1
    return tested


def rank(rows):
    basis = {}
    for v in rows:
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)


def quadratic():
    rnd = Random(SEED)
    ranks, dense, products = 0, 0, 0
    for _ in range(200):
        n = rnd.randrange(6, 12)
        Y = rnd.getrandbits(2*n-1)
        H = [sum(((Y >> (i+j)) & 1) << j for j in range(n) if i != j)
             for i in range(n)]
        def fn(x):
            return sum((bool((x >> i) & 1) and
                        (H[i] & ((1 << i)-1) & x).bit_count()) for i in range(n)) & 1
        mask = (1 << n)-1
        F = [fn(i) for i in range(1 << n)]
        b = rnd.randrange(2)
        U = mask if rnd.randrange(2) else rnd.randint(1, mask-1)
        fixed = rnd.randint(0,mask) & ~U
        polar = rank([v & U for i,v in enumerate(H) if U & (1 << i)])
        vals = [i for i in range(mask+1) if i & ~U == fixed]
        for s in (0, 1):
            bias = sum((-1)**(F[i]+s*i.bit_count()) for i in vals)
            assert (bias*bias << polar) <= len(vals)**2
        ranks += 1
        if polar >= 8:
            good = sum(F[i] == b and i.bit_count() % 2 == 0 for i in vals)
            assert good*8 >= len(vals)
            dense += 1
        # Generate actual rectangles by intersecting the allowable columns
        # for an arbitrary list of rows, retaining the whole possible other leg.
        U = rnd.randint(1, mask-1)
        V = mask ^ U
        r = rank([v & V for i,v in enumerate(H) if U & (1 << i)])
        rows = [i for i in range(mask+1) if not i & ~U]
        cols = [i for i in range(mask+1) if not i & ~V]
        for _ in range(12):
            chosen = rnd.sample(rows, rnd.randint(1, min(6,len(rows))))
            compatible = [j for j in cols if all(F[i|j] == b for i in chosen)]
            assert ((len(chosen)*len(compatible)) << r) <= (1 << n)
            products += int(bool(compatible))
    return dict(bias_tests=ranks*2, positive_volume=dense, nonempty_rectangles=products)


def splice():
    rng = Random(SEED+1)
    checks = records = 0
    for _ in range(300):
        n,p = 6,5
        allmask = (1 << n)-1
        # Fixed endpoints: piece labels are conjunctions of literals.
        # A small random repertoire, containing a shared satisfiable path.
        colors = list("ABXAB")
        rng.shuffle(colors)
        ell = rng.randrange(1,4)
        patterns = []
        common = rng.randrange(1<<n)
        for j in range(p):
            masks = [rng.randrange(1<<n) for i in range(3)]
            row = [(u, (common if i==0 else rng.randrange(1<<n)) & u)
                    for i,u in enumerate(masks)]
            patterns.append(row)
        def feasible(t, x):
            u,v = t
            return (x & u) == v
        accepted = set()
        words = {}
        for x in range(1<<n):
            choices = [[t for t in row if feasible(t,x)] for row in patterns]
            if not all(choices):
                continue
            accepted.add(x)
            full = []
            for w in product(*choices):
                cov = 0
                for u,v in w:
                    cov |= u
                if cov == allmask:
                    full.append(w)
            if full:
                words[x] = rng.choice(full)
        groups = {}
        for x,w in words.items():
            ns = [[sum(((u >> i)&1) for j,(u,v) in enumerate(w) if colors[j]==col)
                   for col in 'ABX'] for i in range(n)]
            def decode(l):
                core = bad = 0
                for i,a in enumerate(ns):
                    one = a[1-l] == a[2] == 0
                    core |= one << i
                    if ((one and a[l] != ell) or
                            (a[l] == ell and a[1-l] and not a[2])):
                        bad |= 1<<i
                return core,bad
            U,E = decode(0)
            V,G = decode(1)
            outer = [tuple(t for j,t in enumerate(w) if colors[j]!=c) for c in 'AB']
            groups.setdefault((E,G),[]).append((x,U,V,*outer))
        for entries in groups.values():
            for x,U,V,ra,rb in entries:
                for u,rec,c in [(U,ra,"A"),(V,rb,"B")]:
                    for y in range(1<<n):
                        assert all(feasible(t,y) for t in rec) == (not (x^y) & ~u)
                    records += 1
                for a,ua,va,ka,_ in entries:
                    if ka != ra:
                        continue
                    assert (U,V) == (ua,va) and not (x^a) & ~U
                    for b,ub,vb,_,kb in entries:
                        if kb != rb:
                            continue
                        assert (U,V) == (ub,vb) and not (x^b) & ~V
                        z = (a&U) | (b&V) | (x&~(U|V))
                        assert z in accepted
                        assert all(feasible(words[{"A":a,"B":b,"X":x}[c]][j], z)
                                   for j,c in enumerate(colors))
                        checks += 1
    return dict(cylinders=records,spliced_positive=checks)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(seed=SEED, exception_cases=membership(), histograms=dominant(),
                          rank=quadratic(), outer=splice(), common_state=[
                          {"bits": m, "unique_acceptance": True, "prefixes": comb(m,m//2)}
                          for m in (6,8,12,20)]), sort_keys=True, indent=2))
