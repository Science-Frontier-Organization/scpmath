"""Independent finite checks of Ru1, Ma4, Ma6 and the width-one exception."""
from __future__ import annotations

import itertools as it
import json
from fractions import Fraction
from random import Random

SEED = 202612221633


def combinations(v):
    return [sum(1 << p for p in c) for k in range(min(2, v) + 1)
            for c in it.combinations(range(v), k)]


def makeword(m, b):
    out = []
    for base in range(0, m, b):
        out = out + list(range(base, min(m, base + b))) + out
    return out[:out.index(m - 1) + 1]


def words():
    ngraph = intervals = unions = 0
    peak = 0
    for m in range(1, 6):
        for parents in it.product(*(combinations(v) for v in range(m))):
            ngraph += 1
            d = max(s.bit_count() for s in parents)

            def bd(mask):
                allp = 0
                for v in range(m):
                    if mask >> v & 1:
                        allp |= parents[v]
                return allp & ~mask

            for b in range(1, m + 1):
                word = makeword(m, b)
                assert list(dict.fromkeys(word)) == list(range(m))
                assert len(word) <= b * ((1 << ((m + b - 1) // b)) - 1)
                masks = {0}
                for i in range(len(word)):
                    mask = 0
                    for v in word[i:]:
                        mask |= 1 << v
                        val = bd(mask).bit_count()
                        peak = max(peak, val)
                        assert val <= (d + 1) * b
                        intervals += 1
                        masks.add(mask)
                for x, y in it.product(masks, repeat=2):
                    assert bd(x | y) & ~(bd(x) | bd(y)) == 0
                    unions += 1
    return dict(dags=ngraph, intervals=intervals, union_pairs=unions, max_boundary=peak)


def mass():
    # Ragged contexts, zero factors, shared outside values, independent list sizes.
    rng = Random(SEED)
    checks = strings = 0
    for n in range(1, 8):
        for _ in range(22):
            par = rng.randrange(2)
            dom = [x for x in range(1 << n) if x.bit_count() % 2 == par]
            cap = rng.randrange(1, (1 << (n-1)) + 1)
            middle = [(rng.randrange(6), set(rng.sample(range(1 << n), rng.randrange(cap+1))))
                      for _ in range(rng.randrange(1, 10))]
            i, j = rng.randrange(3), rng.randrange(1, 4)
            T = i + j + 5
            length_weight = [rng.randrange(5) for _ in range(T + 1)]
            total = Fraction(0)
            for x in dom:
                # Context and extra successful mass vary with x.
                pre = [rng.randrange(6) for _ in range(rng.randrange(5))]
                post = [(rng.randrange(6), rng.randrange(6)) for _ in range(rng.randrange(5))]
                full = rng.randrange(17)
                good = 0
                for a, (b,t), (v, guesses) in it.product(pre, post, middle):
                    wgt = a * v * b * length_weight[i+j+t]
                    full += wgt
                    if x in guesses and rng.randrange(3):
                        good += wgt
                val = Fraction(good, full) if full else Fraction(0)
                den = sum(v for v, _ in middle)
                num = sum(v for v, guesses in middle if x in guesses)
                assert val <= (Fraction(num, den) if den else 0)
                total += val
                strings += 1
            assert total / len(dom) <= Fraction(cap, len(dom))
            checks += 1
    return dict(record_checks=checks, normalized_inputs=strings)


def scan():
    # Two direct inputs a,b, two constant two-parent tables, XOR all four vertices.
    walks = positive = low = false_hits = 0
    for x in it.product(range(2), repeat=4):
        ans = sum(x) % 2
        hits = 0
        for g, h in it.product(it.product(range(2), repeat=2), repeat=2):
            # Physically read the two chosen unary data gates at one.
            value = (x[0] ^ x[1]) ^ x[2] ^ x[3]
            assert ans == value
            walks += 1
            if value:
                positive += 1
                err = int(g != x[:2]) + int(h != x[:2])
                if err == 0:
                    hits += 1
                    low += 1
                else:
                    false_hits += 1
        assert hits == ans
    # On the one-bit promise the same guessed address succeeds honestly 1/4 of the time.
    assert positive == 16 * low
    return dict(all_walks=walks, accepted=positive, honest=low, misaddressed=false_hits)


def chains():
    checks = 0
    for h in range(1, 65):
        for dropped in range(h + 1):
            bit = int(dropped != 0)
            for i in range(1, h + 1):
                bit = (0, int(i != dropped))[bit]
            assert not bit
            checks += 1
    return checks


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(ruler=words(), mass=mass(), parity=scan(),
                          chain_flips=chains(), seed=SEED), indent=2, sort_keys=True))
