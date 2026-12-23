"""Finite checks of the minimum-layer argument. All masks use least significant bit first."""
import itertools as it
import json
from math import comb, log2, e
import random

SEED = 6221536
rng = random.Random(SEED)


def rectangles(words):
    # A pair of disjoint nonzero XOR differences is equivalent to an embedded 2 by 2.
    for a in words:
        for b, c in it.combinations(words - {a}, 2):
            if (a ^ b) & (a ^ c) == 0 and a ^ b ^ c in words:
                return True
    return False


def satisfying_terms(n, k, pieces):
    d = set()
    terms = []
    for term in it.product(*pieces):
        u = v = 0
        for pos, neg in term:
            u |= pos
            v |= neg
        if u & v:
            continue
        if u.bit_count() < k:
            return None, None
        if u.bit_count() == k:
            d.add(u)
            terms.append((u, v))
    return d, terms


def test_product():
    n, k = 4, 2
    options = [(1 << i, z) for i in range(n) for z in range(1 << n) if not z >> i & 1]
    count = nontrivial = cubes = witnesses = max_cover = 0
    for a, b in it.combinations_with_replacement(list(it.combinations(options, 2)), 2):
        pieces = [a, b]
        D, terms = satisfying_terms(n, k, pieces)
        if not D or rectangles(D):
            continue
        count += 1
        nontrivial += len(D) > 1
        first = {u: v for u, v in terms}
        mass = 0
        for y in range(1 << n):
            cubes += 1
            possible = [{p for p, z in part if y & p == p and not y & z} for part in pieces]
            executable = {u for u, v in first.items() if y & u == u and not y & v}
            mass += len(executable)
            if not all(possible):
                assert not executable
                continue
            assert min(map(len, possible)) <= 1
            products = set()
            for p, q in it.product(*possible):
                assert not p & q and p | q in D
                products.add(p | q)
            assert executable <= products and len(products) == len(possible[0]) * len(possible[1])
            max_cover = max(max_cover, len(executable))
            witnesses += len(executable)
        assert mass == sum(1 << (n - (p | z).bit_count()) for p, z in first.items())
    assert nontrivial and max_cover >= 2
    return dict(sound=count, multiple_words=nontrivial, y_checks=cubes,
                total_executable=witnesses, max_executable=max_cover)


def test_omissions():
    n = 9
    one = list(it.combinations(range(n), 3))
    pos = [sum(1 << i for i in u) for u in one]
    near = exact = matched = violated_without_repair = 0
    for _ in range(60000):
        x, y = rng.sample(pos, 2)
        I = rng.randint(1, n - 1)
        a, b = (sum(1 << i for i in rng.sample(range(n), I)) for _ in range(2))
        if (x & a).bit_count() != (y & b).bit_count() or (x ^ y) & a:
            continue
        parts = [[(z & u, u & ~z) for z, u in [(x, a), (y, b)]],
                 [(z & ~u, ((1 << n) - 1) & ~u & ~z) for z, u in [(x, a), (y, b)]]]
        D, terms = satisfying_terms(n, 3, parts)
        if not D or rectangles(D):
            continue
        matched += 1
        assert (x & a) == (y & b)
        m = (b & ~a).bit_count()
        assert not m or any((p == y and n - (p | v).bit_count() >= m) for p, v in terms)
        assert (a ^ b).bit_count() == 2 * m
        if m <= 1:
            near += 1
            if a == b:
                exact += 1
        if m > 0:
            violated_without_repair += 1
    assert matched > near > exact > 0 and violated_without_repair, (matched,near,exact)
    return dict(matched=matched, near=near, exact=exact, needs_repair=violated_without_repair)


def mult(x, y):
    return (x if y & 1 else 0) ^ ([0, 2, 3, 1][x] if y & 2 else 0)


def cyclic(x):
    p = 0
    for i, value in enumerate(x):
        q = 1
        for j in range(4):
            p ^= mult(x[(i + j + 1) % len(x)], q)
            q = mult(q, value)
    return p


def field_checks():
    N = 12
    g = 5
    checks = 0
    for i in range(g):
        for coeffs in it.product(range(4), repeat=g-1):
            x = [0]*g
            for j, a in enumerate(coeffs):
                x[(i+j+1) % g] = a
            delta = []
            for t in range(4):
                x[i] = t
                p = 0
                for a in reversed(coeffs):
                    p = mult(p, t) ^ a
                delta.append(cyclic(x) ^ p)
            for t in range(4):
                assert delta[t] == delta[0] ^ mult(t, delta[0] ^ delta[1])
                checks += 1
    circuit = []
    accepts = set()
    for y in range(1 << N):
        xs = [(y >> (2*i)) & 3 for i in range(g)]
        predicate = (cyclic(xs) & 1) == ((y >> 10) & 1)
        total = y.bit_count()
        if total > 6 or (total == 6 and predicate):
            accepts.add(y)
        # Directly compute the positive and negative rails at weight 6.
        if total == 6:
            for i in range(N):
                assert (((y & ~(1 << i)).bit_count() >= 6) == (not (y >> i) & 1))
        if y < 1 << 10 and total == 5:
            b = cyclic(xs) & 1
            circuit.append(y | b << 10 | (1-b) << 11)
    for y in accepts:
        for i in range(N):
            assert y | (1 << i) in accepts
    assert len(set(circuit)) == len(circuit) == comb(10,5)
    assert all(y in accepts and y.bit_count() == 6 for y in circuit)
    return dict(field=4, affine_checks=checks, function_inputs=1 << N,
                sample_support=len(circuit), layer=sum(y.bit_count() == 6 for y in accepts))


def rates():
    H = lambda x: x*log2(e/x)
    d, delta, rho, t = 2**-84, 2**-120, 2**-140, 2**140
    a0 = delta/(32*t)
    assert H(rho)+H(2/t)+t*a0 < delta/4
    assert H(rho)+rho+H(delta)+7*a0+8*H(3*delta) < d/4
    assert 2*(H(2**-39)+2**-39) < 2**-28
    return dict(inequalities=3)


if __name__ == "__main__":
    print(json.dumps(dict(seed=SEED, product=test_product(), omissions=test_omissions(),
                          cyclic=field_checks(), rates=rates()), indent=2, sort_keys=True))
