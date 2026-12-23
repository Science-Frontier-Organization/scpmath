"""Exhaust one-bit lifting invariants and path-cut witnesses. Integer masks are bit vectors."""
import json
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

SEED = 202612221852


def parity(x):
    return x.bit_count() & 1


def rank(rows):
    base = {}
    for r in rows:
        while r:
            p = r.bit_length() - 1
            if p not in base:
                base[p] = r
                break
            r ^= base[p]
    return len(base)


def span(rows, vec):
    base = {}
    for j, z in enumerate(rows):
        r, t = z, 1 << j
        while r:
            i = r.bit_length()-1
            if i not in base:
                base[i] = (r, t)
                break
            a, b = base[i]
            r, t = r ^ a, t ^ b
    t = 0
    while vec:
        i = vec.bit_length()-1
        if i not in base:
            return None
        a, b = base[i]
        vec ^= a
        t ^= b
    return t


def cover_degree(n, cubes, dual=True):
    # Cube is (constrained mask, required bits).
    entries = [[] for _ in range(n+1)]
    all_words = range(1 << n)
    root = (1 << (1 << n))-1
    for j, (mask, val) in enumerate(cubes):
        for a in all_words:
            if mask & a:
                continue
            terms = sum(1 << z for z in all_words if z & (mask|a) == val|a)
            entries[(mask|a).bit_count()].append((j, terms))
    old = []
    for deg, row in enumerate(entries):
        rows = old+row
        t = span([z for _, z in rows], root)
        if t is not None:
            evidence = [0]*len(cubes)
            for r, (j, terms) in enumerate(rows):
                if t >> r & 1:
                    evidence[j] ^= terms
            w = 0
            if dual:
                # Independent check by solving for w in the evaluation basis.
                cc = [root] + [z for _, z in old]
                w = span([sum(((a >> i) & 1) << j for j, a in enumerate(cc))
                          for i in all_words], 1)
                assert w is not None and parity(w) and all(not parity(w & z) for _, z in old)
            return deg, evidence, w
        old = rows
    raise AssertionError("uncovered")


def price(Ps):
    t = 1 << (len(Ps)-1)
    for b in range(1, len(Ps)+1):
        queue, have = [0], {0}
        for z in queue:
            if z & t:
                return b
            for i, p in enumerate(Ps):
                q = z ^ (1 << i)
                if z & p == p and q.bit_count() <= b and q not in have:
                    have.add(q)
                    queue.append(q)
    raise AssertionError


def violations(Ps, fix):
    cubes = [(p | (1 << i), p) for i, p in enumerate(Ps)]
    t = 1 << (len(Ps)-1)
    if not fix:
        cubes.append((t, t))
    else:
        cubes[-1] = (Ps[-1], Ps[-1])
    return cubes


def mat_checks(Ps):
    p = price(Ps)
    n = len(Ps)
    d, _, w = cover_degree(n, violations(Ps, False), False)
    assert d == p
    m = n-1
    cubes = violations(Ps, True)
    q, _, w = cover_degree(m, cubes)
    assert p-1 <= q <= p
    count = 1 << m
    zmax = count-1
    W = [sum(((w >> (i ^ j ^ zmax)) & 1) << j for j in range(count))
         for i in range(count)]
    assert all(parity(W[i] & W[j]) == (i == j) for i in range(count) for j in range(count))
    bound = 2*sum(comb(m, i) for i in range((m-q)//2+1))
    leafrank = 0
    for mask, val in cubes:
        # Every one of these XOR-compatible row/column rectangles.
        for a in range(count):
            if a & ~mask:
                continue
            row = [j for j in range(count) if j & mask == a]
            col = sum(1 << j for j in range(count) if j & mask == a ^ val ^ mask)
            part = rank(W[j] & col for j in row)
            assert part <= bound
            leafrank = max(leafrank, part)
    return p, q, leafrank


def maps():
    cnt = Counter()
    for n in range(2, 6):
        for ps in product(*([x for x in range(1 << i) if x.bit_count() <= 2]
                            for i in range(n))):
            mask = 0
            for p in ps:
                mask |= p
            if mask != (1 << (n-1))-1:
                continue
            a, b, c = mat_checks(ps)
            cnt[n, a, b, c] += 1
    rng = Random(SEED)
    for n in range(6, 8):
        for _ in range(24):
            Ps = [0, 1]+[(1 << (i-1)) | (1 << rng.randrange(i)) for i in range(2, n)]
            a, b, c = mat_checks(Ps)
            cnt[n, a, b, c] += 1
    return dict(total=sum(cnt.values()), price_and_restricted_degree={
        str(k): v for k, v in sorted(cnt.items())})


def all_covers():
    # All 3^2 possible subcubes, all subfamilies that cover four points.
    pool = [(m, v) for m in range(4) for v in range(4) if v & ~m == 0]
    checked = 0
    for s in range(1, 1 << len(pool)):
        cubes = [c for i, c in enumerate(pool) if s >> i & 1]
        if not all(any((z & m) == v for m, v in cubes) for z in range(4)):
            continue
        d, masks, w = cover_degree(2, cubes)
        assert all(sum((term >> z) & 1 for term in masks) % 2 == 1 for z in range(4))
        assert all(all((z & m) == v for z in range(4) if term >> z & 1)
                   for (m, v), term in zip(cubes, masks))
        assert d <= 2 and parity(w)
        checked += 1
    return checked


def coordinated():
    # Three-gate chain. Exhaust its 32 complete tables. A full read decision tree,
    # and a thrifty evaluator. Prefix/suffix counts are ordinary bits modulo two.
    n = 3
    cells = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)]
    def calc(a):
        bits = [a[0]]
        for i in range(1, n):
            bits.append(a[cells.index((i, bits[-1]))])
        return tuple(bits)
    def forced(x):
        return {i: x[v] for i, (v, a) in enumerate(cells) if not v or x[v-1] == a}
    def combine(x, y):
        X, Y = forced(x), forced(y)
        return tuple(X.get(i, Y.get(i, 0)) for i in range(len(cells)))
    hist = Counter(calc(a) for a in product((0, 1), repeat=len(cells)))
    assert set(hist.values()) == {4}
    tests = 0
    for x, y in product(hist, repeat=2):
        if not x[-1] or y[-1]:
            continue
        pos, neg = combine(x, y), combine(y, x)
        assert calc(pos) == x and calc(neg) == y
        assert all((i in forced(x) and i in forced(y)) or a == b
                   for i, (a, b) in enumerate(zip(pos, neg)))
        # Full read ordered decision tree telescoping from negative to positive.
        total = 0
        for i in range(len(cells)):
            a, b = pos[:i]+neg[i:], pos[:i+1]+neg[i+1:]
            if calc(a)[-1] != calc(b)[-1]:
                v, addr = cells[i]
                assert x[v] != y[v] and (not v or x[v-1] == y[v-1] == addr)
                total ^= 1
        assert total == 1
        # State bisection on the two thrifty computations.
        l, r = -1, n-1
        while r-l > 1:
            i = (l+r)//2
            if x[i] == y[i]:
                l = i
            else:
                r = i
        assert x[r] != y[r] and (not r or x[r-1] == y[r-1])
        tests += 1
    return tests


def conflicts():
    # The paths (p and not p) OR (q and not q) OR (not p and r and not r).
    # Parallel edges and repeated literals permitted. All paths impossible.
    seqs = [[(0, 1), (0, 0)], [(1, 1), (1, 0)], [(0, 0), (2, 1), (2, 0)]]
    edges = []
    nxt = 2
    for path in seqs:
        prev = 0
        for j, (i, b) in enumerate(path):
            target = 1 if j+1 == len(path) else nxt
            if target != 1:
                nxt += 1
            edges.append((prev, target, i, b))
            prev = target
    cubes = []
    for cut in range(1 << nxt):
        if cut & 3 != 1:
            continue
        guards = {(i, 1-b) for u, v, i, b in edges if cut >> u & 1 and not cut >> v & 1}
        d = dict(guards)
        if len(d) == len(guards):
            cubes.append((sum(1 << i for i in d), sum(b << i for i, b in d.items())))
    cost, _, _ = cover_degree(3, cubes)
    hyper = [{i for i, b in p if (i, 1-b) in p} for p in seqs]
    tau = min(len(q) for size in range(4) for q in combinations(range(3), size)
              if all(set(q) & h for h in hyper))
    assert cost <= tau == 3
    return dict(cuts=len(cubes), degree=cost, transversal=tau)


def unary_rank():
    out = {}
    for n in range(2, 10):
        d = 1 << (n-2)
        p = [(1,)+a+(1,) for a in product(range(2), repeat=n-2)]
        q = [(0,)+a+(0,) for a in product(range(2), repeat=n-2)]
        for fill in [0, 1]:
            rows = []
            for x in p:
                r = 0
                for j, y in enumerate(q):
                    z = 1
                    for i in range(1, n):
                        if z == y[i-1]:
                            z = y[i]
                        elif z == x[i-1]:
                            z = x[i]
                        else:
                            z = fill
                    assert bool(z) == all(a != b for a, b in zip(x, y))
                    r |= z << j
                rows.append(r)
            assert rank(rows) == d
        out[n] = d
    return out


if __name__ == "__main__":
    print(json.dumps(dict(seed=SEED, Xr=maps(), two_bit_covers=all_covers(),
                          coordinated_pairs=coordinated(), Xc=conflicts(), Xc6=unary_rank()), indent=2))
