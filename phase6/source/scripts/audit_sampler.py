"""Independently check minimality and ordered isomorphism of U and Sa samples."""
from random import Random
from pathlib import Path
import json, runpy

mod = runpy.run_path(str(Path(__file__).with_name("orbit_sampler.py")))
prepare, representative, draw = (mod[k] for k in ("prepare", "representative", "draw"))
seed = 202612221307
rng = Random(seed)


def graph_count():
    for m in range(1, 5):
        possible = [(u, v) for v in range(m) for u in range(v)]
        for mask in range(1 << len(possible)):
            g = [[] for _ in range(m)]
            for i, (u, v) in enumerate(possible):
                if mask & (1 << i):
                    g[v].append(u)
            yield g
    yield [[], [0], [0], [0], [0, 1], [0, 1, 4], [2, 3, 5], []]
    yield [[], [], [0, 0, 0, 1], [2, 2], [], [2, 0, 3]]


def canonical(N, rules):
    # Ordered backwards traversal records equalities and all sharing.
    parent = {z: (x, y) for x, y, z in rules}
    assert len(parent) == len(rules) and 1 not in parent
    assert all(1 <= i <= N for triple in rules for i in triple)
    labels = {1: 0, N: 1}
    todo = [N]
    code = []
    for z in todo:
        for x in parent[z]:
            if x not in labels:
                labels[x] = len(labels)
                todo.append(x)
            code.append(labels[x])
    assert set(parent) == set(todo)
    return tuple(code)


def audit():
    stats = dict(seed=seed, dags=0, layouts=0, relabelings=0, deletions=0,
                 insufficient_rejected=0, invalid_order_rejected=0)
    for g in graph_count():
        stats["dags"] += 1
        k, c = rng.choice([1, 2, 3]), rng.choice([1, 2, 4])
        _, cap = prepare(g, k, c)
        for sat in (False, True):
            lo = cap["minimum_saturated" if sat else "minimum_unsaturated"]
            N = lo + rng.randrange(5)
            try:
                representative(g, k, c, total=lo-1, saturated=sat)
                raise AssertionError("accepted insufficient capacity")
            except ValueError:
                stats["insufficient_rejected"] += 1
            info, X = representative(g, k, c, total=N, saturated=sat)
            stats["layouts"] += 1
            assert info["N"] == N
            assert (len(X) == N-1 if sat else
                    len(X)+1+cap["all_slots"]-cap["active_slots"] <= N//2)
            code = canonical(N, X)
            for _ in range(3):
                Y = draw(N, X, rng)
                assert canonical(N, Y) == code
                # Least fixed point by repeated scanning in a scrambled order.
                seen = {1}
                old = 0
                while old != len(seen):
                    old = len(seen)
                    for x, y, z in Y:
                        if x in seen and y in seen:
                            seen.add(z)
                assert N in seen and len(seen) == info["actual"] == len(Y)+1
                stats["relabelings"] += 1
            assert all(x < z and y < z for x, y, z in X)
            assert sorted(X, key=lambda t:t[2]) == X
            # Single deletions on the representative in its topological order.
            for _, _, omitted in X:
                seen = {1}
                for x, y, z in X:
                    if z != omitted and x in seen and y in seen:
                        seen.add(z)
                assert N not in seen
                stats["deletions"] += 1
    for bad in [[[0]], [[1], [0]], [[], [-1]], [[], [2], []]]:
        try:
            prepare(bad, 2, 4)
            raise AssertionError("non-topological DAG list")
        except ValueError:
            stats["invalid_order_rejected"] += 1
    stats["large_alphabet_dimensions_only"] = prepare([[], [0], [0], [1, 2]], 4**7, 4)[1]
    return stats


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2, sort_keys=True))
