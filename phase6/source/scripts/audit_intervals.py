"""Exhaustive two-transition ordered strips and local search checks for Sf3, Sf10."""
import json
from itertools import combinations, product
from random import Random

SEED = 202612221831


def choices(seq):
    return (s for r in range(1, len(seq) + 1) for s in combinations(seq, r))


def gate(row, spec):
    mode, ps = spec
    if not ps:
        return mode
    return int((all if mode else any)(row[x] for x in ps))


def ordered(gs):
    return all(not a or not b or a[-1] <= b[0]
               for i, (_, a) in enumerate(gs) for _, b in gs[i+1:])


def derive(old, prev_l, prev_u, gs):
    """All scan results, using only prev_l, prev_u, gate constants and old facts."""
    ends, certs = set(), set()
    for i, (mode, ps) in enumerate(gs):
        domains = {p: [b for b in old if b[0] <= p <= b[1]] for p in ps}
        new = set()
        for ss in choices(ps):
            guard = (all if mode else any)((prev_u if p in ss else prev_l)[p] for p in ps)
            if not guard:
                continue
            for names in product(*(domains[p] for p in ss)):
                new.add((i, names[-1]))
                new.update((a, names[-1]) for a, b in ends if b == names[0])
        certs.update((a, i) for a, _ in new)
        ends.update(new)
    return certs


def transfer(st, gs):
    l, u, t, certs, family = st
    ll, uu, tt = (tuple(gate(r, g) for g in gs) for r in (l, u, t))
    facts = derive(certs, l, u, gs)
    assert all(all(tt[p] == uu[p] for p in range(a, b+1)) for a, b in facts)
    implied = tuple(int(ll[p] or (uu[p] and any(a <= p <= b for a, b in facts)))
                    for p in range(len(tt)))
    assert tt == implied

    # Construct the distinguished forest separately, including proof costs.
    old_for = {p: I for I, _ in family for p in range(I[0], I[1]+1)}
    runs = []
    charged = []
    for j, (mode, ps) in enumerate(gs):
        if ll[j] or not tt[j]:
            continue
        active = [p for p in ps if t[p] and not l[p]]
        assert active
        if not mode:
            active = active[:1]
        ids = [old_for[p] for p in active]
        if not runs or runs[-1][-1] != ids[0]:
            runs.append([j, j, 0, None])
        cur = runs[-1]
        cur[1] = j
        cur[2] += 1
        for I in ids:
            if I != cur[-1]:
                charged.append(I)
                cur[2] += dict(family)[I]
                cur[-1] = I
    assert charged == sorted(set(charged))
    forest = tuple(((a, b), cost) for a, b, cost, _ in runs)
    assert all(I in facts for I, _ in forest)
    assert sum(cost for _, cost in forest) <= len(gs) + sum(c for _, c in family)
    return ll, uu, tt, frozenset(facts), forest


def start(t):
    fam = tuple(((j, j), 1) for j, b in enumerate(t) if b)
    return (0,)*len(t), (1,)*len(t), tuple(t), frozenset(dict(fam)), fam


def all_strips():
    n = 3
    pool = [(b, ()) for b in (0, 1)] + [(0, (i,)) for i in range(n)] + [
        (b, pair) for b in (0, 1) for pair in combinations(range(n), 2)]
    rows = [gs for gs in product(pool, repeat=n) if ordered(gs)]
    states = {start(t): 1 for t in product((0, 1), repeat=n)}
    memo, widths, counts = {}, [], []
    for _ in range(2):
        nxt = {}
        for st, multiplicity in states.items():
            for gs in rows:
                key = (st, gs)
                if key not in memo:
                    memo[key] = transfer(st, gs)
                after = memo[key]
                nxt[after] = nxt.get(after, 0) + multiplicity
        states = nxt
        widths.append(len(states))
        counts.append(sum(states.values()))
    assert counts[-1] == 8 * len(rows)**2
    # A forced zero in the middle must not prevent upper attainment.
    t = transfer(start([1]), ((1, (0,)), (0, ()), (1, (0,))))
    assert t[2] == (1, 0, 1) and (0, 2) in t[3]
    # Deleting the wire-order assumption would derive a false interval.
    bad = ((0, (0,)), (0, (1,)), (0, (0,)))
    l, u, t, certs, _ = start([1, 0])
    assert not ordered(bad) and (0, 2) in derive(certs, l, u, bad) and not gate(t, bad[1])
    return dict(ordered_rows=len(rows), counts=counts, distinct_states=widths,
                memoized_transitions=len(memo), crossing_counterexample=True)


def local_search():
    count = 0
    for a, b, l, r, x, y in product((0, 1), repeat=6):
        # l,r are A membership and x,y are B membership of the two parents.
        pos, neg = (a and not l and not r, a and not l, a and not r, a), (
            not b, not (b and not y), not (b and not x), not (b and not x and not y))
        for p, q in product((0, 1), repeat=2):
            def W(t):
                return (t[0] or (t[1] and q)) or (p and (t[2] or (t[3] and q)))
            if a and p >= l and q >= r:
                assert W(pos)
            if b and p <= 1-x and q <= 1-y:
                assert not W(neg)
            count += 1
        if any(s and not t for s, t in zip(pos, neg)):
            assert a and b and not (l and x) and not (r and y)
    return count


def stretches():
    rng = Random(SEED)
    steps = 0
    for _ in range(300):
        w = rng.randint(2, 8)
        st = start([rng.randrange(2) for _ in range(w)])
        for _ in range(16):
            gs, lo = [], 0
            for j in range(w):
                hi = rng.randint(lo, w-1)
                ps = sorted(rng.choices(range(lo, hi+1), k=rng.randint(0, 5)))
                # Duplicate ports have identical values; normalize for the scan.
                gs.append((rng.randrange(2), tuple(sorted(set(ps)))))
                if ps:
                    lo = ps[-1]
            assert ordered(gs)
            st = transfer(st, gs)
            steps += 1
    return steps


if __name__ == "__main__":
    print(json.dumps({"seed": SEED, "Sf3": all_strips(), "Sf10": local_search(),
                      "long_strips": stretches()}, indent=2))
