"""Compile one representative of U3 or Sa3 for a supplied logical DAG.

Input is a JSON array of incoming lists, topologically ordered and zero-based.
Physical rule names start at 1. Unused label slots count toward capacity.
No hidden rejection experiment is needed. A toy DAG is not a hardness proof.
"""
import argparse
import json
from random import Random


def prepare(parents, alphabet, front):
    if not parents or type(alphabet) is not int or alphabet < 1 or type(front) is not int or front < 1:
        raise ValueError("positive alphabet, multiplier and vertex count required")
    m = len(parents)
    outgoing = [[] for _ in parents]
    for v, row in enumerate(parents):
        for j, u in enumerate(row):
            if type(u) is not int or not 0 <= u < v:
                raise ValueError("each predecessor must be a strictly earlier integer")
            outgoing[u].append((v, j))
    e = sum(map(len, outgoing))
    copy = sum(max(0, 2 * len(row) - 2) for row in outgoing)
    a = 2*m + e
    n = front*a
    linear = 2*m + 2*e + copy
    A = linear + e
    D = alphabet*linear + alphabet**2*e
    r = D + m
    h = 2*n + A + 2*(m + copy + n - a)
    return outgoing, dict(vertices=m, edges=e, copy_arcs=copy, data=a, front_pool=n,
                          active_slots=A, all_slots=D, post_pool=r, old_active=h,
                          minimum_unsaturated=2*(h+D-A), minimum_saturated=h+6*r)


def representative(parents, alphabet=2, front=4, *, saturated=True, total=None):
    outgoing, info = prepare(parents, alphabet, front)
    minimum = info["minimum_saturated" if saturated else "minimum_unsaturated"]
    N = minimum if total is None else total
    if type(N) is not int or N < minimum:
        raise ValueError(f"insufficient capacity, need at least {minimum}")
    rules = []

    def create(x, y):
        z = len(rules)+2
        assert 1 <= x < z and 1 <= y < z
        rules.append((x, y, z))
        return z

    def combine(row):
        if not row:
            raise ValueError("empty terminal conjunction")
        while len(row) > 1:
            row = [create(row[i], row[i+1]) for i in range(0, len(row)-1, 2)] + (
                [row[-1]] if len(row) % 2 else [])
        return row[0]

    def pool(size, base):
        return [create(base, base) for _ in range(size)]

    n, a = info["front_pool"], info["data"]
    p, q = pool(n, 1), pool(n, 1)
    # Under W0 every actually selected leaf has a private pair.
    leaves = [create(x, y) for x, y in zip(p, q)]
    data = iter(leaves[:a])
    checks, partners, ports = [], [], {}

    def copytree(x, dests):
        if len(dests) == 1:
            ports[dests[0]] = x
        elif len(dests) > 1:
            mid = len(dests)//2
            for half in (dests[:mid], dests[mid:]):
                c = create(1, 1)
                partners.append(c)
                copytree(create(x, c), half)

    for v, row in enumerate(parents):
        av, tv = next(data), next(data)
        z = combine([av] + [create(ports[v, j], next(data)) for j in range(len(row))])
        checks.append(create(z, tv))
        copytree(z, outgoing[v])
    assert next(data, None) is None and len(partners) == info["copy_arcs"]
    h = combine(checks + partners + leaves[a:])
    assert h == info["old_active"] == len(rules) + 1

    if saturated:
        r = info["post_pool"]
        left, right, b = (pool(r, h) for _ in range(3))
        rest = [create(x, y) for x, y in zip(left, right)]
        end = combine([h] + [create(x, y) for x, y in zip(rest, b)])
        assert end == minimum
        while end < N:
            end = create(end, end)
        assert end == N == len(rules)+1
    else:
        u, v, w = rules[-1]
        assert w == h
        rules[-1] = (u, v, N)
    return dict(info, N=N, saturated=saturated, alphabet=alphabet, front=front,
                actual=len(rules)+1, isolated=N-len(rules)-1), rules


def draw(N, rules, rng):
    inner = list(range(2, N))
    rng.shuffle(inner)
    name = [0, 1] + inner + [N]
    return sorted((name[x], name[y], name[z]) for x, y, z in rules)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parents", help="JSON, for example [[],[0],[0],[1,2]]")
    parser.add_argument("--alphabet", type=int, default=2)
    parser.add_argument("--front", type=int, default=4)
    parser.add_argument("--total", type=int)
    parser.add_argument("--unsaturated", action="store_true")
    parser.add_argument("--seed", type=int, default=202612221307)
    parser.add_argument("--count", type=int, default=1, help="zero for sizes only")
    parser.add_argument("--sizes", action="store_true", help="sizes only, before allocating physical points")
    args = parser.parse_args()
    if not __debug__ or args.count < 0:
        raise ValueError("keep assertions and use a nonnegative count")
    logical = json.loads(args.parents)
    if args.sizes or not args.count:
        print(json.dumps(prepare(logical, args.alphabet, args.front)[1], indent=2))
    else:
        info, X = representative(logical, args.alphabet, args.front,
                                 saturated=not args.unsaturated, total=args.total)
        rng = Random(args.seed)
        print(json.dumps({"layout": info, "seed": args.seed,
                          "samples": [draw(info["N"], X, rng) for _ in range(args.count)]}))
