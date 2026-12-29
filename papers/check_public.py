"""Finite checks for selected extensions in papers/AUDIT.md. Standard library only.

Run from the repository root with python -I -B papers/check_public.py.
These checks cover specific constructions and identities, not asymptotic proofs.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, fsum, gcd, log, sqrt


@cache
def compositions(n):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(1, n + 1) for tail in compositions(n - i))


@cache
def cut(p, q, n):
    """Paper II, (3)–(6). Enumerate every ordered split of the n columns."""
    if p == q:
        return n
    if 2 * p <= q:
        return max(min(len(parts), *(cut(p, q - p, v) for v in parts))
                   for parts in compositions(n))
    return max(min(min(parts), sum(cut(2*p - q, p, v) for v in parts))
               for parts in compositions(n))


def check_indexing():
    count = 0
    for q in range(1, 8):
        for p in range(1, q + 1):
            if gcd(p, q) != 1:
                continue
            previous = 0
            for n in range(1, 13):
                k = cut(p, q, n)
                root = max(i for i in range(1, n + 1) if i**q <= n)
                assert previous <= k and root**p <= k and k**q <= n**p
                if root**q == n:
                    assert k == root**p
                previous = k
                count += 1
    assert (cut(2, 3, 6), cut(2, 3, 7)) == (2, 3)
    print(f"II   {count} exponent/length pairs, k(6)=2 and k(7)=3 for 2/3")


@cache
def centers(n):
    """Smallest radius-one covering by direct enumeration for n <= 4."""
    cube = range(1 << n)
    for size in range(1, len(cube) + 1):
        for subset in combinations(cube, size):
            if all(any((x ^ y).bit_count() <= 1 for y in subset) for x in cube):
                return subset
    raise AssertionError("Missing cover")


def separations(x, y):
    # Path bit 0 is the first stage. A rise after a zero costs one.
    mismatch = x ^ y
    return (mismatch & ~((mismatch << 1) | 1)).bit_count()


def check_recoding():
    """Paper III, (10) and Corollary 4. Check the attaining family in original coordinates."""
    cases = 0
    for d in range(1, 6):
        prefixes = [(1 << i) - 1 for i in range(d + 1)]
        for mask in range(1, 1 << d):
            def parity(y):
                return (mask & y).bit_count() % 2

            u, v = sorted(([p for p in prefixes if parity(p) == j] for j in (0, 1)), key=len)
            n = len(v) - 1
            cover = centers(n)

            def path(block, word):
                result = 0
                for i, prefix in enumerate(block):
                    if (word >> i) & 1:
                        result ^= prefix
                return result

            def extend(t, sign):
                return (t << 1) | ((t.bit_count() + sign) % 2)

            records = []
            for i in range(1 << (len(u) - 1)):
                a = path(u, extend(i, 0))
                for t in range(1 << n):
                    k = t if t in cover else next(z for z in cover if (z ^ t).bit_count() == 1)
                    x = a ^ path(v, extend(k, 0))
                    y0 = a ^ path(v, extend(t, 1))
                    y1 = a ^ u[0] ^ path(v, extend(t, 0))
                    records.append((x, y0, y1))
            control, left, right = zip(*records)
            assert len(set(left)) == len(set(right)) == 1 << (d - 1)
            assert set(map(parity, left)).isdisjoint(map(parity, right))
            assert all(separations(x, y) == 0 for x, y in zip(control, left))
            # Each unavoidable exception must cost exactly one in this pairing.
            forced = [min(separations(x, y) for x in control) for y in right]
            assert forced == [separations(x, y) for x, y in zip(control, right)]
            assert max(forced) <= 1
            assert Fraction(sum(forced), len(right)) == 1 - Fraction(len(cover), 1 << n)
            cases += 1
    print(f"III  {cases} nonzero parity masks over d=1..5")


def check_inverse():
    """Paper VI, Corollary 6.8. Integer arithmetic for K(U(n)) = n."""
    cases = 0
    for v in range(2, 9):
        for u in range(1, v):
            if gcd(u, v) != 1:
                continue
            for n in range(201):
                lo, hi = 0, n**v
                while lo < hi:
                    m = (lo + hi) // 2
                    if m**u < n**v:
                        lo = m + 1
                    else:
                        hi = m
                assert n**v <= lo**u < (n + 1)**v
                cases += 1
    print(f"VI   {cases} exact power-map inversions")


def check_envelopes():
    """Paper XI, (2.22)–(2.24) and (6.5). Check budget rounding on discrete envelopes."""
    cases = allocations = 0
    points = (1, 1/3, 1/8, 1/65)
    for size in range(1, len(points) + 1):
        for atoms in combinations(points, size):
            for power in range(1, 25):
                b = 1 << power
                depths = [1 << i for i in range(power + 1)]
                Q = {t: sum(q <= 1/t for q in atoms) / size for t in depths}
                h = max(t for t in depths if t <= b * Q[t])
                V = fsum(sqrt(t * Q[t] / b) for t in depths if t <= h)
                cap = h + ceil(2 * h * log(b * V / h))
                assert b * V >= h and h <= cap <= 2 * b * V + 1
                cases += 1
                if V >= 1/256:
                    continue
                blocks = [(2*t, fsum((1-q)**(t-1) for q in atoms) / size)
                          for t in depths if t <= cap]
                A = fsum(sqrt(k * s) for k, s in blocks)
                cost = sum(k * ceil(b * sqrt(s / k) / (2 * A)) for k, s in blocks)
                assert 4 * cap <= b / 20 and cost <= b
                allocations += 1
    assert allocations > 0
    print(f"XI   {cases} envelope/budget pairs, {allocations} nontrivial RMSE allocations")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_indexing()
    check_recoding()
    check_inverse()
    check_envelopes()
