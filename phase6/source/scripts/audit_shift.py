"""Independent small tests of the binary shift construction in BOOLEAN_EXPLICIT.
Standard library only. Large parameters use integer bounds, never large table enumeration.
"""
import itertools
import json
import random
from collections import Counter

SEED = 202612221700


def act(x, s):
    v = 0
    while x:
        lo = x & -x
        v ^= s >> (lo.bit_length() - 1)
        x ^= lo
    return v


def horner(a, x, bits):
    v = 0
    for row in reversed(a):
        v = row ^ act(x, v)
    return v & ((1 << bits) - 1)


def direct(a, x, m, bits):
    v = 0
    idx = [i for i in range(m) if x >> i & 1]
    for j, row in enumerate(a):
        for group in itertools.product(idx, repeat=j):
            v ^= row >> sum(group)
    return v & ((1 << bits) - 1)


def coefficient_rows(m, d, ell, x):
    # Form the coefficient mask of each output, independently of the simulator.
    mask = 1
    addr = 0
    w = ell + m*d
    for j in range(d):
        addr ^= mask << (j*w)
        nxt = 0
        for i in range(m):
            if x >> i & 1:
                nxt ^= mask << i
        mask = nxt
    return [addr << t for t in range(ell)]


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            bit = v.bit_length()
            if bit not in basis:
                basis[bit] = v
                break
            v ^= basis[bit]
    return len(basis)


def tiny():
    checks = pairs = 0
    for m, d, ell in [(1, 1, 2), (1, 2, 2), (2, 2, 1), (2, 2, 2)]:
        N = ell+d*m
        for pts in itertools.combinations(range(1 << m), d):
            freq = Counter()
            for seed in itertools.product(range(1 << N), repeat=d):
                value = tuple(horner(seed, x, ell) for x in pts)
                freq[value] += 1
                checks += 1
            assert len(freq) == 1 << (ell*d) and set(freq.values()) == {1 << (d*(N-ell))}
            pairs += 1
    return dict(fibers=pairs, seeds_times_point_lists=checks)


def grid_ranks():
    checks = 0
    for m, d in [(2, 4), (3, 2), (3, 4), (3, 8), (4, 4), (4, 8)]:
        for ell in range(1, 4):
            A = [coefficient_rows(m, d, ell, x) for x in range(1 << m)]
            for pts in itertools.combinations(A, d):
                assert rank(itertools.chain.from_iterable(pts)) == d*ell
                checks += 1
    return checks


def rate_checks():
    p = 1 << 42
    C = (2*p-1)*8*p
    side = 1 << 100
    D = side*side
    step = D*(4+64*D*C)+64*C
    count = 0
    for u in [2, 3, 101, (1 << 137) - 1]:
        for padding in (0, 1, step-1):
            N = step*u+padding+1
            b = 64*u
            n, L = C*b, 8*p*b
            g, t = 2*L, n//65536
            k = (p-1)*L
            assert n == L+2*k and n%65536 == 0 and g < n//4
            assert D*(4*u+D*n)+n+padding+1 == N
            assert divmod(N-1, step) == (u, padding) and N//step <= 4*u
            assert n+2*n*side+64*u <= 4*u*D
            assert t//512 > 94*g+b and t%512 == 0
            assert n//2048 > 12*t+92*g+b+4
            assert 2*(k+1) <= L*(1 << min(100, b))
            count += 1
    return dict(checks=count, step=str(step), first_length=str(2*step+1))


def randomized():
    rng = random.Random(SEED)
    checks = 0
    for _ in range(400):
        d, m, ell = rng.randrange(1, 6), rng.randrange(1, 9), rng.randrange(1, 5)
        n = ell + d*m
        a = [rng.randrange(1 << n) for _ in range(d)]
        x = rng.randrange(1 << m)
        seed = sum(row << (n*j) for j, row in enumerate(a))
        value = sum(((row & seed).bit_count() & 1) << t
                    for t, row in enumerate(coefficient_rows(m, d, ell, x)))
        assert value == horner(a, x, ell) == direct(a, x, m, ell)
        a[0] ^= value
        assert horner(a, x, ell) == 0
        checks += 1
    return checks


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(seed=SEED, tiny=tiny(), ranks=grid_ranks(), three_ways=randomized(),
                          rates=rate_checks()), indent=2, sort_keys=True))
