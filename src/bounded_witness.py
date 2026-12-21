"""Independent offline verification suite for SCPmath Phase 4 (+ Phase 4 Repair):
1. CoprimePascal(m, n, k): exact HS-stratified minimal common witness size & HS,
   explicit Pascal tree evaluation, DAG compression & linear-time local checking,
   reachable-leaf exact-s padding check (s >= 5k + 6), and exact-integer
   asymptotic ratio log2(W) / log2^2(s) at k = floor(log2 s) up to s = 2^100.
2. Unbounded-fan-in AC circuits -> conflict-free total single-valued GEN magma
   via left-comb wire chains (exhaustive edge cases + seeded random DAG suite).
3. Fan-in-2 NC^2 circuits -> pure FL (t, g)-copy strict layering (no depth
   computation; Bug C fix) + memoryless FL DFS slice graph enumeration + layered
   guarded-graph single-valued magma (tight & overestimated D_bound).
4. Bienvenu et al. (2017) skinny NDL metrics for repeated-squaring R_pair^k:
   exact depth d, minimal weight nu(G), and sd = 2d + ceil(log2 nu(G)) + ceil(log2 e).
5. General O(s^2 (k+1)) HS-preserving shared-skeleton DAG construction and
   local transition verification on CoprimePascal and random 3/4-state automata.
6. Bug A regression: reachable dead-state padding (PadState, <= 5-node witnesses)
   and history-alphabet padding (PadAlpha), exhaustive shape verification,
   R_k preservation, and exact gamma-padding arithmetic checks.
7. Bug B regression: Theta(log N) counterexamples A_first1, A_first1_reach
   (<= 3-node reachable), and A_ge1 on leftComb (HS = 1) and all 23 shapes of
   1..5 leaves, plus exact general 8-track spine template BFS verification.
"""
from __future__ import annotations

import math
import random


def hs_step(a: int, b: int) -> int:
    return a + 1 if a == b else max(a, b)


def pascal_sum(h: int, k: int) -> int:
    """Exact sum_{j=0}^k C(h, j) via Pascal recurrence."""
    if h <= 0 or k <= 0:
        return 1
    row = [1] * (k + 1)
    for _ in range(h):
        new_row = [1]
        for j in range(1, k + 1):
            new_row.append(row[j] + row[j - 1])
        row = new_row
    return row[k]


def build_pascal_tree(d: int, k: int):
    if d == 0 or k == 0:
        return ("L",)
    return ("N", build_pascal_tree(d - 1, k), build_pascal_tree(d - 1, k - 1))


def tree_stats(t) -> tuple[int, int, int, int]:
    """Returns (size, leaves, height, hs)."""
    if t[0] == "L":
        return (1, 1, 0, 0)
    sl, ll, hl, hsl = tree_stats(t[1])
    sr, lr, hr, hsr = tree_stats(t[2])
    return (1 + sl + sr, ll + lr, 1 + max(hl, hr), hs_step(hsl, hsr))


def eval_cp_label(m: int, n: int, k: int, kind: str, d: int, idx: int, c: int, t):
    """Evaluate explicit Pascal tree labeling for CoprimePascal(m, n, k)."""
    mod = m if kind == "A" else n
    if t[0] == "L":
        if c == 0 or idx == 0:
            return (kind, idx, c)
        return ("D",)
    ip = (idx - 1) % mod
    lv = eval_cp_label(m, n, k, kind, d - 1, ip, c, t[1])
    rv = eval_cp_label(m, n, k, kind, d - 1, ip, c - 1, t[2])
    if lv[0] == kind and rv[0] == kind and lv[1] == rv[1] and lv[2] == rv[2] + 1:
        return (kind, (lv[1] + 1) % mod, lv[2])
    return ("D",)


def cp_min_witness_dp(m: int, n: int, k: int) -> tuple[int, int]:
    """Exact DP computing minimal explicit tree size and HS for target (A_{m-1,k}, B_{n-1,k}).
    Returns (min_size, min_hs_at_min_size) using exact bottom-up closure over (pair, hs).
    """
    dead = ("D",)
    leaves = {}
    for c in range(k + 1):
        as_ = [(("A", 0, c) if c > 0 else ("A", i, 0)) for i in (range(1) if c > 0 else range(m))]
        bs_ = [(("B", 0, c) if c > 0 else ("B", j, 0)) for j in (range(1) if c > 0 else range(n))]
        for a in as_:
            for b in bs_:
                leaves[(a, b, 0)] = (1, {})
        # also single-kind / dead pairs aren't needed to form target (A, B)

    # Exact minimum-size DP by HS budget <= k using Dijkstra-style relaxation on (pair)
    # Wait: size strictly increases when combining two non-empty subtrees, so exact
    # min_size[a, b, h] can be computed directly in increasing order of h and size!
    import heapq
    # States are (a_kind, i, c1) x (b_kind, j, c2) with c1 == c2 (reachable A,B pairs).
    # Note: in CoprimePascal, internal rule merges (A(i,c), A(i,c-1)) -> A((i+1)%m, c)
    # and (B(j,c), B(j,c-1)) -> B((j+1)%n, c), so c1 == c2 holds inductively!
    dist: dict[tuple[int, int, int, int], int] = {}
    pq: list[tuple[int, int, int, int, int]] = []
    # (size, h, i, j, c)
    for c in range(k + 1):
        if c == 0:
            for i in range(m):
                for j in range(n):
                    key = (i, j, 0, 0)
                    dist[key] = 1
                    heapq.heappush(pq, (1, 0, i, j, 0))
        else:
            key = (0, 0, c, 0)
            dist[key] = 1
            heapq.heappush(pq, (1, 0, 0, 0, c))

    # Index settled states by (c, h) for fast exact combination
    settled: dict[tuple[int, int], dict[tuple[int, int], int]] = {}
    target = (m - 1, n - 1, k)
    best_target: tuple[int, int] | None = None
    best_size_overall = None

    while pq:
        sz, h, i, j, c = heapq.heappop(pq)
        key = (i, j, c, h)
        if dist.get(key, 10**30) < sz:
            continue
        if best_size_overall is not None and sz > best_size_overall:
            break
        if (i, j, c) == target:
            if best_target is None or (sz, h) < best_target:
                best_target = (sz, h)
                best_size_overall = sz
        settled.setdefault((c, h), {})[(i, j)] = sz
        # Combine with settled states at (c-1, h2) as right child, or (c+1, h1) as left child
        if c > 0:
            for h2 in range(k + 1):
                nh = hs_step(h, h2)
                if nh > k:
                    continue
                sz2 = settled.get((c - 1, h2), {}).get((i, j))
                if sz2 is not None:
                    nsz = 1 + sz + sz2
                    nkey = ((i + 1) % m, (j + 1) % n, c, nh)
                    if nsz < dist.get(nkey, 10**30):
                        dist[nkey] = nsz
                        heapq.heappush(pq, (nsz, nh, (i + 1) % m, (j + 1) % n, c))
        if c < k:
            for h1 in range(k + 1):
                nh = hs_step(h1, h)
                if nh > k:
                    continue
                sz1 = settled.get((c + 1, h1), {}).get((i, j))
                if sz1 is not None:
                    nsz = 1 + sz1 + sz
                    nkey = ((i + 1) % m, (j + 1) % n, c + 1, nh)
                    if nsz < dist.get(nkey, 10**30):
                        dist[nkey] = nsz
                        heapq.heappush(pq, (nsz, nh, (i + 1) % m, (j + 1) % n, c + 1))

    assert best_target is not None, f"Target unreachable for {(m, n, k)}"
    return best_target


def cp_build_and_verify_dag(m: int, n: int, k: int) -> dict:
    """Build shared-skeleton DAG witness for CoprimePascal(m, n, k) and verify
    every local transition, HS bound, and exact tree size without expanding!"""
    D = m * n - 1
    nodes: list[dict] = []
    memo: dict[tuple[int, int, int, int], int] = {}

    def make(d: int, r: int, i: int, j: int) -> int:
        key = (d, r, i, j)
        if key in memo:
            return memo[key]
        if d == 0 or r == 0:
            nid = len(nodes)
            nodes.append({"kind": "leaf", "p": ("A", i, r), "q": ("B", j, r), "hs": 0, "size": 1})
        else:
            ip = (i - 1) % m
            jp = (j - 1) % n
            lid = make(d - 1, r, ip, jp)
            rid = make(d - 1, r - 1, ip, jp)
            l = nodes[lid]
            rg = nodes[rid]
            nid = len(nodes)
            nodes.append({
                "kind": "node",
                "left": lid,
                "right": rid,
                "p": ("A", i, r),
                "q": ("B", j, r),
                "hs": hs_step(l["hs"], rg["hs"]),
                "size": 1 + l["size"] + rg["size"],
            })
        memo[key] = nid
        return nid

    root_id = make(D, k, m - 1, n - 1)
    # Linear-time annotated DAG verification (O(|V|))
    for nid, nd in enumerate(nodes):
        if nd["kind"] == "leaf":
            p, q = nd["p"], nd["q"]
            assert p[2] == 0 or p[1] == 0
            assert q[2] == 0 or q[1] == 0
            assert nd["hs"] == 0 and nd["size"] == 1
        else:
            l = nodes[nd["left"]]
            r = nodes[nd["right"]]
            assert nd["left"] < nid and nd["right"] < nid
            assert l["p"][0] == "A" and r["p"][0] == "A"
            assert l["p"][1] == r["p"][1] and l["p"][2] == r["p"][2] + 1
            assert nd["p"] == ("A", (l["p"][1] + 1) % m, l["p"][2])
            assert l["q"][0] == "B" and r["q"][0] == "B"
            assert l["q"][1] == r["q"][1] and l["q"][2] == r["q"][2] + 1
            assert nd["q"] == ("B", (l["q"][1] + 1) % n, l["q"][2])
            assert nd["hs"] == hs_step(l["hs"], r["hs"])
            assert nd["size"] == 1 + l["size"] + r["size"]

    root = nodes[root_id]
    assert root["p"] == ("A", m - 1, k) and root["q"] == ("B", n - 1, k)
    assert root["hs"] == min(D, k)
    assert root["size"] == 2 * pascal_sum(D, k) - 1
    assert len(nodes) <= m * n * (k + 1)
    return {"dag_nodes": len(nodes), "expanded_size": root["size"], "root_hs": root["hs"]}


def cp_min_witness_dp_with_pad(m: int, n: int, k: int, pad_cnt: int) -> tuple[int, int]:
    """Independent full-state-pair DP for CoprimePascal(m, n, k) WITH pad_cnt actual
    1-node leaf-reachable dead states ('PD', idx) and complete transition table on
    Q_full x Q_full (no shortcut restricting to (A, B) pairs)."""
    import heapq
    dead = ("D",)
    leaf_states = []
    for i in range(m):
        leaf_states.append(("A", i, 0))
    for j in range(n):
        leaf_states.append(("B", j, 0))
    for c in range(1, k + 1):
        leaf_states.append(("A", 0, c))
        leaf_states.append(("B", 0, c))
    for idx in range(pad_cnt):
        leaf_states.append(("PD", idx))

    def step_u(ql, qr):
        if ql[0] == "A" and qr[0] == "A" and ql[1] == qr[1] and ql[2] == qr[2] + 1:
            return ("A", (ql[1] + 1) % m, ql[2])
        if ql[0] == "B" and qr[0] == "B" and ql[1] == qr[1] and ql[2] == qr[2] + 1:
            return ("B", (ql[1] + 1) % n, ql[2])
        return dead

    dist: dict[tuple, int] = {}
    pq: list[tuple[int, int, tuple, tuple]] = []
    for p in leaf_states:
        for q in leaf_states:
            key = (p, q, 0)
            dist[key] = 1
            heapq.heappush(pq, (1, 0, p, q))

    settled_by_h: list[list[tuple]] = [[] for _ in range(k + 1)]
    target = (("A", m - 1, k), ("B", n - 1, k))
    best_target: tuple[int, int] | None = None
    best_sz: int | None = None

    while pq:
        sz, h, p, q = heapq.heappop(pq)
        key = (p, q, h)
        if dist.get(key, 10**30) < sz:
            continue
        if best_sz is not None and sz > best_sz:
            break
        if (p, q) == target:
            if best_target is None or (sz, h) < best_target:
                best_target = (sz, h)
                best_sz = sz
        cur_pair = (p, q, sz)
        for h2 in range(k + 1):
            nh = hs_step(h, h2)
            if nh > k:
                continue
            for (p2, q2, sz2) in settled_by_h[h2]:
                nsz = 1 + sz + sz2
                np = step_u(p, p2)
                nq = step_u(q, q2)
                nk = (np, nq, nh)
                if nsz < dist.get(nk, 10**30):
                    dist[nk] = nsz
                    heapq.heappush(pq, (nsz, nh, np, nq))
                np2 = step_u(p2, p)
                nq2 = step_u(q2, q)
                nk2 = (np2, nq2, nh)
                if nsz < dist.get(nk2, 10**30):
                    dist[nk2] = nsz
                    heapq.heappush(pq, (nsz, nh, np2, nq2))
        nh = hs_step(h, h)
        if nh <= k:
            np = step_u(p, p)
            nq = step_u(q, q)
            nsz = 1 + sz + sz
            nk = (np, nq, nh)
            if nsz < dist.get(nk, 10**30):
                dist[nk] = nsz
                heapq.heappush(pq, (nsz, nh, np, nq))
        settled_by_h[h].append(cur_pair)

    assert best_target is not None, f"Target unreachable with pad_cnt={pad_cnt}"
    return best_target


def check_coprime_pascal() -> dict:
    cases = [(2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 5, 2), (3, 4, 2), (3, 4, 3), (3, 5, 2), (4, 5, 2)]
    results = []
    for m, n, k in cases:
        assert math.gcd(m, n) == 1
        s = (m + n) * (k + 1) + 1
        D = m * n - 1
        expected_size = 2 * pascal_sum(D, k) - 1
        expected_hs = min(D, k)
        min_sz, min_hs = cp_min_witness_dp(m, n, k)
        assert min_sz == expected_size, (m, n, k, min_sz, expected_size)
        assert min_hs == expected_hs, (m, n, k, min_hs, expected_hs)
        explicit_checked = False
        if m * n <= 12 and expected_size <= 2000:
            pt = build_pascal_tree(D, k)
            assert tree_stats(pt) == (expected_size, pascal_sum(D, k), 0 if k == 0 else D, expected_hs)
            assert eval_cp_label(m, n, k, "A", D, m - 1, k, pt) == ("A", m - 1, k)
            assert eval_cp_label(m, n, k, "B", D, n - 1, k, pt) == ("B", n - 1, k)
            explicit_checked = True
        dag_info = cp_build_and_verify_dag(m, n, k)
        results.append({
            "m": m, "n": n, "k": k, "s": s, "D": D,
            "min_size": min_sz, "min_hs": min_hs,
            "expected_size": expected_size, "explicit_checked": explicit_checked,
            "dag_nodes": dag_info["dag_nodes"],
        })

    # Verify exact-s padding via 1-node reachable leaf dead states (s >= 5k + 6)
    exact_s_checks = []
    for k in (1, 2, 3):
        s_min = 5 * k + 6
        for s_target in (s_min, s_min + 1, s_min + 5):
            r = ((s_target - 1) // (k + 1) - 1) // 2
            assert r >= 2
            m, n = r, r + 1
            s_base = (m + n) * (k + 1) + 1
            pad_cnt = s_target - s_base
            assert pad_cnt >= 0
            # Independent FULL Q_full x Q_full DP actually containing pad_cnt leaf-reachable dead states!
            min_sz, min_hs = cp_min_witness_dp_with_pad(m, n, k, pad_cnt)
            expected_sz = 2 * pascal_sum(m * n - 1, k) - 1
            assert min_sz == expected_sz and min_hs == min(m * n - 1, k)
            exact_s_checks.append({
                "k": k, "s_target": s_target, "m": m, "n": n,
                "s_base": s_base, "leaf_pad_states": pad_cnt,
                "min_size": min_sz, "min_hs": min_hs,
                "full_padded_dp_verified": True,
            })

    # Exact-integer asymptotic table at k = floor(log2 s) (c = 1), up to s = 2^100
    def exact_pascal_sum_comb(h: int, k: int) -> int:
        return sum(math.comb(h, j) for j in range(min(h, k) + 1))

    asymp = []
    for s_target in (64, 128, 256, 512, 1024, 1 << 20, 1 << 40, 1 << 100):
        k = s_target.bit_length() - 1
        assert (1 << k) <= s_target < (1 << (k + 1))
        r = (s_target - 1) // (k + 1)
        r = (r - 1) // 2
        assert r >= 2
        m, n = r, r + 1
        s_eff = (m + n) * (k + 1) + 1
        assert s_eff <= s_target, (s_target, s_eff, m, n, k)
        W_lo = 2 * exact_pascal_sum_comb(m * n - 1, k) - 1
        U = s_target * (s_target + 1) // 2 - 1
        W_hi = 2 * exact_pascal_sum_comb(U, k) - 1
        log2_s = math.log2(s_target) if s_target <= (1 << 52) else float(k)
        log2_W_lo = (W_lo.bit_length() - 1) + math.log2(W_lo / (1 << (W_lo.bit_length() - 1))) if W_lo.bit_length() > 500 else math.log2(W_lo)
        log2_W_hi = (W_hi.bit_length() - 1) + math.log2(W_hi / (1 << (W_hi.bit_length() - 1))) if W_hi.bit_length() > 500 else math.log2(W_hi)
        log_s2 = log2_s ** 2
        asymp.append({
            "s_target": str(s_target) if s_target > (1 << 50) else s_target,
            "k": k,
            "m": str(m) if m > (1 << 50) else m,
            "n": str(n) if n > (1 << 50) else n,
            "s_eff": str(s_eff) if s_eff > (1 << 50) else s_eff,
            "log2_W_lo": round(log2_W_lo, 4),
            "log2_W_hi": round(log2_W_hi, 4),
            "ratio_lo": round(log2_W_lo / log_s2, 4),
            "ratio_hi": round(log2_W_hi / log_s2, 4),
            "dag_bound_lo": str(m * n * (k + 1)) if m > (1 << 20) else m * n * (k + 1),
            "dag_bound_hi": str(s_target * s_target * (k + 1)) if s_target > (1 << 20) else s_target * s_target * (k + 1),
        })
    return {"cases": results, "exact_s_padded": exact_s_checks, "asymptotic_c1": asymp}


# --- Part 2: Unbounded-fan-in AC circuits -> single-valued GEN magma ---

def eval_ac_circuit(gates: list[tuple], x: list[bool]) -> list[bool]:
    vals: list[bool] = []
    for g in gates:
        kind = g[0]
        if kind == "C0":
            vals.append(False)
        elif kind == "C1":
            vals.append(True)
        elif kind == "POS":
            vals.append(x[g[1]])
        elif kind == "NEG":
            vals.append(not x[g[1]])
        elif kind == "AND":
            vals.append(all(vals[u] for u in g[1]))
        elif kind == "OR":
            vals.append(any(vals[u] for u in g[1]))
        else:
            raise ValueError(kind)
    return vals


def ac_and_depths(gates: list[tuple]) -> list[int]:
    ds: list[int] = []
    for g in gates:
        kind = g[0]
        if kind in ("C0", "C1", "POS", "NEG"):
            ds.append(0)
        elif kind == "AND":
            us = g[1]
            ds.append(0 if not us else 1 + max(ds[u] for u in us))
        elif kind == "OR":
            us = g[1]
            ds.append(0 if not us else max(ds[u] for u in us))
    return ds


def ac_magma_closure(gates: list[tuple], x: list[bool]) -> dict[tuple, int]:
    """Compute exact magma closure with minimum HS for each generated element."""
    op: dict[tuple[tuple, tuple], tuple] = {}
    base: list[tuple] = []
    for gi, g in enumerate(gates):
        kind = g[0]
        if kind == "C1":
            base.append(("G", gi))
        elif kind == "POS" and x[g[1]]:
            base.append(("G", gi))
        elif kind == "NEG" and not x[g[1]]:
            base.append(("G", gi))
        elif kind == "OR":
            base.append(("SEL", gi))
            for u in g[1]:
                pair = (("SEL", gi), ("G", u))
                if pair in op:
                    assert op[pair] == ("G", gi), "conflict in OR rule"
                op[pair] = ("G", gi)
        elif kind == "AND":
            us = g[1]
            if not us:
                base.append(("G", gi))
            else:
                base.append(("WIRE", gi, 0))
                for i, u in enumerate(us):
                    lhs = ("WIRE", gi, i)
                    rhs = ("G", u)
                    out = ("G", gi) if i + 1 == len(us) else ("WIRE", gi, i + 1)
                    pair = (lhs, rhs)
                    assert pair not in op, "conflict in AND rule"
                    op[pair] = out

    # Exact minimum-HS closure (monotone Dijkstra over HS)
    min_hs: dict[tuple, int] = {b: 0 for b in base}
    # Index rules by lhs and rhs for fast relaxation
    by_lhs: dict[tuple, list[tuple[tuple, tuple]]] = {}
    by_rhs: dict[tuple, list[tuple[tuple, tuple]]] = {}
    for (a, b), c in op.items():
        by_lhs.setdefault(a, []).append((b, c))
        by_rhs.setdefault(b, []).append((a, c))

    import heapq
    pq: list[tuple[int, tuple]] = [(0, b) for b in base]
    settled: set[tuple] = set()
    while pq:
        h, e = heapq.heappop(pq)
        if e in settled:
            continue
        settled.add(e)
        for b, c in by_lhs.get(e, ()):
            if b in settled:
                nh = hs_step(h, min_hs[b])
                if nh < min_hs.get(c, 10**9):
                    min_hs[c] = nh
                    heapq.heappush(pq, (nh, c))
        for a, c in by_rhs.get(e, ()):
            if a in settled:
                nh = hs_step(min_hs[a], h)
                if nh < min_hs.get(c, 10**9):
                    min_hs[c] = nh
                    heapq.heappush(pq, (nh, c))
    return min_hs


def check_ac_magma() -> dict:
    edge_circuits = [
        ("fanin8_and", 8, [("POS", i) for i in range(8)] + [("AND", list(range(8)))]),
        ("fanin8_or", 8, [("POS", i) for i in range(8)] + [("OR", list(range(8)))]),
        ("empty_and", 1, [("AND", [])]),
        ("empty_or", 1, [("OR", [])]),
        ("unary_and", 1, [("POS", 0), ("AND", [0])]),
        ("dup_and", 2, [("POS", 0), ("POS", 1), ("AND", [0, 0, 1, 0])]),
        ("shared_mixed", 4, [
            ("POS", 0), ("NEG", 1), ("POS", 2), ("NEG", 3),
            ("CONST1" if False else "C1",),
            ("C0",),
            ("OR", [0, 1, 1]),
            ("AND", [6, 2, 3, 6]),
            ("AND", [0, 2, 4]),
            ("OR", [7, 8, 5]),
        ]),
    ]
    edge_summaries = []
    for name, nvars, gates in edge_circuits:
        ds = ac_and_depths(gates)
        # Check exhaustive for small nvars, plus structured edge assignments for fanin8
        if nvars <= 4:
            assignments = [[bool((mask >> i) & 1) for i in range(nvars)] for mask in range(1 << nvars)]
        else:
            assignments = [
                [True] * 8,
                [False] * 8,
                [i != 7 for i in range(8)],
                [i == 3 for i in range(8)],
                [i % 2 == 0 for i in range(8)],
                [i % 2 == 1 for i in range(8)],
            ]
        max_out_hs = 0
        true_cnt = 0
        false_cnt = 0
        for x in assignments:
            vals = eval_ac_circuit(gates, x)
            cl = ac_magma_closure(gates, x)
            for gi in range(len(gates)):
                in_cl = ("G", gi) in cl
                assert in_cl == vals[gi], (name, x, gi, in_cl, vals[gi])
                if in_cl:
                    assert cl[("G", gi)] <= ds[gi] + 1, (name, x, gi, cl[("G", gi)], ds[gi])
            if vals[-1]:
                true_cnt += 1
                max_out_hs = max(max_out_hs, cl[("G", len(gates) - 1)])
            else:
                false_cnt += 1
        if name == "fanin8_and":
            assert max_out_hs == 1, f"expected fanin8_and min_hs == 1, got {max_out_hs}"
        if name == "fanin8_or":
            assert max_out_hs == 1, f"expected fanin8_or min_hs == 1, got {max_out_hs}"
        edge_summaries.append({
            "name": name, "runs": len(assignments),
            "true_runs": true_cnt, "false_runs": false_cnt,
            "and_depth": ds[-1], "max_min_hs": max_out_hs,
        })

    # Seeded random unbounded-fan-in AC DAGs
    rng = random.Random(20261222)
    rand_runs = 0
    rand_gate_checks = 0
    rand_true = 0
    rand_false = 0
    for _ in range(60):
        nvars = rng.randint(2, 5)
        ngates = rng.randint(6, 18)
        gates: list[tuple] = []
        for gi in range(ngates):
            if gi < 2:
                gates.append(rng.choice([("C0",), ("C1",), ("POS", rng.randrange(nvars)), ("NEG", rng.randrange(nvars))]))
            else:
                kind = rng.choice(["POS", "NEG", "C0", "C1", "AND", "OR", "AND", "OR"])
                if kind == "C0":
                    gates.append(("C0",))
                elif kind == "C1":
                    gates.append(("C1",))
                elif kind in ("POS", "NEG"):
                    gates.append((kind, rng.randrange(nvars)))
                else:
                    fanin = rng.randint(0, min(6, gi))
                    gates.append((kind, [rng.randrange(gi) for _ in range(fanin)]))
        ds = ac_and_depths(gates)
        for _ in range(8):
            x = [rng.choice([False, True]) for _ in range(nvars)]
            vals = eval_ac_circuit(gates, x)
            cl = ac_magma_closure(gates, x)
            rand_runs += 1
            for gi in range(ngates):
                rand_gate_checks += 1
                assert (("G", gi) in cl) == vals[gi]
                if vals[gi]:
                    assert cl[("G", gi)] <= ds[gi] + 1
            if vals[-1]:
                rand_true += 1
            else:
                rand_false += 1
    return {
        "edge_circuits": edge_summaries,
        "random_circuits": 60,
        "random_runs": rand_runs,
        "random_gate_checks": rand_gate_checks,
        "random_true": rand_true,
        "random_false": rand_false,
    }


# --- Part 3: Fan-in-2 NC^2 circuits -> strict layering + DFS slice magma ---

def eval_fanin2(gates: list[tuple], x: list[bool]) -> list[bool]:
    vals: list[bool] = []
    for g in gates:
        k = g[0]
        if k == "C0":
            vals.append(False)
        elif k == "C1":
            vals.append(True)
        elif k == "POS":
            vals.append(x[g[1]])
        elif k == "NOT":
            vals.append(not vals[g[1]])
        elif k == "AND":
            vals.append(vals[g[1]] and vals[g[2]])
        elif k == "OR":
            vals.append(vals[g[1]] or vals[g[2]])
        else:
            raise ValueError(k)
    return vals


def fl_copy_layer_circuit(gates: list[tuple], D_bound: int) -> tuple[list[list[tuple]], int, tuple[int, int]]:
    """Pure FL (t, g)-copy strict layering (Bug C fix):
    Layer 0 holds a copy of every gate g (leaf value for C0/C1/POS, C0 for internal).
    Layer t (1 <= t <= D_bound) holds a copy of every gate g referencing only layer t-1:
    ID(g) for leaf gates and NOT(u) / AND(u, v) / OR(u, v) for internal gates.
    ZERO gate-depth computation is performed."""
    M = len(gates)
    layer0: list[tuple] = []
    for g in gates:
        if g[0] in ("C0", "C1", "POS"):
            layer0.append(g)
        else:
            layer0.append(("C0",))
    layers: list[list[tuple]] = [layer0]
    for _t in range(1, D_bound + 1):
        lt: list[tuple] = []
        for gi, g in enumerate(gates):
            k = g[0]
            if k in ("C0", "C1", "POS"):
                lt.append(("ID", gi))
            elif k == "NOT":
                lt.append(("NOT", g[1]))
            else:
                lt.append((k, g[1], g[2]))
        layers.append(lt)
    return layers, D_bound, (D_bound, M - 1)


def circuit_true_depth(gates: list[tuple]) -> int:
    """Helper used only by test harness to select D_bound >= true depth."""
    depths: list[int] = []
    for g in gates:
        k = g[0]
        if k in ("C0", "C1", "POS"):
            depths.append(0)
        elif k == "NOT":
            depths.append(depths[g[1]] + 1)
        else:
            depths.append(max(depths[g[1]], depths[g[2]]) + 1)
    return max(depths) if depths else 0


def _resolve_gate_along_path(layers: list[list[tuple]], t_end: int, root_idx: int, p: tuple[int, ...]) -> tuple[int, bool]:
    """Memoryless FL resolver: walks path p bit-by-bit using only (cur_t, cur_g).
    Returns (gate_idx_at_end_of_p, valid_path)."""
    cur_t = t_end
    cur_g = root_idx
    for step in p:
        g = layers[cur_t][cur_g]
        k = g[0]
        if k in ("C0", "C1"):
            return (-1, False)
        elif k in ("ID", "NOT"):
            if step != 0:
                return (-1, False)
            cur_g = g[1]
        elif k in ("AND", "OR"):
            if step == 0:
                cur_g = g[1]
            elif step == 1:
                cur_g = g[2]
            else:
                return (-1, False)
        else:
            return (-1, False)
        cur_t -= 1
    return (cur_g, True)


def build_dfs_slice_graph_fl(layers: list[list[tuple]], t_start: int, t_end: int, root_idx: int):
    """Memoryless FL enumerator for the DFS graph H_{j, root} matching Lean's CDfsReach.
    Uses NO recursion stack and NO visited set: iterates over all (p, ctx) with
    |p| <= H and |ctx| = count_of_1s(p), resolving cur_g by walking p with O(1) indices."""
    H = t_end - t_start
    edges: list[tuple] = []
    verts: set[tuple] = set()
    for length in range(H + 1):
        for p_mask in range(1 << length):
            p = tuple((p_mask >> i) & 1 for i in range(length))
            gidx, ok = _resolve_gate_along_path(layers, t_end, root_idx, p)
            if not ok:
                continue
            r_cnt = sum(p)
            for c_mask in range(1 << r_cnt):
                ctx = tuple(bool((c_mask >> i) & 1) for i in range(r_cnt))
                v = ("E", p, ctx)
                verts.add(v)
                if length == H:
                    for b in (False, True):
                        w = ("R", p, ctx, b)
                        verts.add(w)
                        edges.append(("G", v, w, gidx, b))
                else:
                    g = layers[t_end - length][gidx]
                    k = g[0]
                    if k == "C0":
                        w = ("R", p, ctx, False)
                        verts.add(w)
                        edges.append(("U", v, w))
                    elif k == "C1":
                        w = ("R", p, ctx, True)
                        verts.add(w)
                        edges.append(("U", v, w))
                    elif k == "ID":
                        c = ("E", p + (0,), ctx)
                        verts.add(c)
                        edges.append(("U", v, c))
                        for b in (False, True):
                            w = ("R", p, ctx, b)
                            verts.add(w)
                            edges.append(("U", ("R", p + (0,), ctx, b), w))
                    elif k == "NOT":
                        c = ("E", p + (0,), ctx)
                        verts.add(c)
                        edges.append(("U", v, c))
                        for b in (False, True):
                            w = ("R", p, ctx, not b)
                            verts.add(w)
                            edges.append(("U", ("R", p + (0,), ctx, b), w))
                    elif k in ("AND", "OR"):
                        cL = ("E", p + (0,), ctx)
                        verts.add(cL)
                        edges.append(("U", v, cL))
                        for b1 in (False, True):
                            cR = ("E", p + (1,), (b1,) + ctx)
                            verts.add(cR)
                            edges.append(("U", ("R", p + (0,), ctx, b1), cR))
                            for b2 in (False, True):
                                out_b = (b1 and b2) if k == "AND" else (b1 or b2)
                                w = ("R", p, ctx, out_b)
                                verts.add(w)
                                edges.append(("U", ("R", p + (1,), (b1,) + ctx, b2), w))
                    else:
                        raise ValueError(k)
    return edges, len(verts)


def eval_sliced_dfs_magma(gates: list[tuple], x: list[bool], d0: int, D_bound: int | None = None) -> dict:
    if D_bound is None:
        D_bound = circuit_true_depth(gates)
    layers, D, (out_t, out_idx) = fl_copy_layer_circuit(gates, D_bound)
    # Build slice boundaries: 0 = b_0 < b_1 < ... < b_B = D
    boundaries = list(range(0, D, d0))
    if not boundaries or boundaries[-1] != D:
        boundaries.append(D)
    B = len(boundaries) - 1

    op: dict[tuple[tuple, tuple], tuple] = {}
    base: list[tuple] = []
    # Layer 0 base truths (both True and False!)
    for idx, g in enumerate(layers[0]):
        k = g[0]
        if k == "C0":
            val = False
        elif k == "C1":
            val = True
        elif k == "POS":
            val = x[g[1]]
        else:
            raise ValueError(k)
        base.append(("N", 0, idx, val, ("R", (), (), val)))

    max_graph_verts = 0
    slice_graphs: dict[tuple[int, int], list[tuple]] = {}
    for j in range(1, B + 1):
        t_start = boundaries[j - 1]
        t_end = boundaries[j]
        for gidx in range(len(layers[t_end])):
            edges, nv = build_dfs_slice_graph_fl(layers, t_start, t_end, gidx)
            max_graph_verts = max(max_graph_verts, nv)
            # Exact sharp CDfsReach bound: 3 * (3^(H+1) - 1) // 2
            assert nv <= 3 * (3 ** (t_end - t_start + 1) - 1) // 2
            slice_graphs[(j, gidx)] = edges
            base.append(("N", j, gidx, None, ("E", (), ())))
            for eidx, e in enumerate(edges):
                if e[0] == "U":
                    _, u, v = e
                    tag = ("UT", j, gidx, eidx)
                    base.append(tag)
                    pair = (("N", j, gidx, None, u), tag)
                    assert pair not in op
                    op[pair] = ("N", j, gidx, None, v)
                else:
                    _, u, v, prev_g, prev_b = e
                    gtag = ("GT", j, gidx, eidx)
                    base.append(gtag)
                    wait = ("W", j, gidx, eidx)
                    p1 = (gtag, ("N", j - 1, prev_g, prev_b, ("R", (), (), prev_b)))
                    assert p1 not in op
                    op[p1] = wait
                    p2 = (("N", j, gidx, None, u), wait)
                    assert p2 not in op
                    op[p2] = ("N", j, gidx, None, v)
            # Expose settled outputs under uniform boundary node key
            for b in (False, True):
                ftag = ("FIN", j, gidx, b)
                base.append(ftag)
                pfin = (("N", j, gidx, None, ("R", (), (), b)), ftag)
                if pfin in op:
                    raise AssertionError("conflict on FIN")
                op[pfin] = ("N", j, gidx, b, ("R", (), (), b))

    # Minimum-HS closure via monotone Dijkstra
    import heapq
    min_hs: dict[tuple, int] = {}
    pq: list[tuple[int, tuple]] = []
    for b in base:
        if b not in min_hs:
            min_hs[b] = 0
            heapq.heappush(pq, (0, b))
    by_lhs: dict[tuple, list[tuple[tuple, tuple]]] = {}
    by_rhs: dict[tuple, list[tuple[tuple, tuple]]] = {}
    for (a, b), c in op.items():
        by_lhs.setdefault(a, []).append((b, c))
        by_rhs.setdefault(b, []).append((a, c))
    settled: set[tuple] = set()
    while pq:
        h, e = heapq.heappop(pq)
        if e in settled:
            continue
        settled.add(e)
        for b, c in by_lhs.get(e, ()):
            if b in settled:
                nh = hs_step(h, min_hs[b])
                if nh < min_hs.get(c, 10**9):
                    min_hs[c] = nh
                    heapq.heappush(pq, (nh, c))
        for a, c in by_rhs.get(e, ()):
            if a in settled:
                nh = hs_step(min_hs[a], h)
                if nh < min_hs.get(c, 10**9):
                    min_hs[c] = nh
                    heapq.heappush(pq, (nh, c))

    # Verify true values of all layers against direct eval
    layer_vals: list[list[bool]] = []
    for t in range(D + 1):
        lv = []
        for g in layers[t]:
            k = g[0]
            if k == "C0":
                lv.append(False)
            elif k == "C1":
                lv.append(True)
            elif k == "POS":
                lv.append(x[g[1]])
            elif k == "ID":
                lv.append(layer_vals[t - 1][g[1]])
            elif k == "NOT":
                lv.append(not layer_vals[t - 1][g[1]])
            elif k == "AND":
                lv.append(layer_vals[t - 1][g[1]] and layer_vals[t - 1][g[2]])
            elif k == "OR":
                lv.append(layer_vals[t - 1][g[1]] or layer_vals[t - 1][g[2]])
        layer_vals.append(lv)

    # Check dual equivalence and HS bound for every boundary gate
    max_boundary_hs = 0
    checks = 0
    for j in range(1, B + 1):
        t_end = boundaries[j]
        for gidx in range(len(layers[t_end])):
            true_b = layer_vals[t_end][gidx]
            has_t = ("N", j, gidx, True, ("R", (), (), True)) in min_hs
            has_f = ("N", j, gidx, False, ("R", (), (), False)) in min_hs
            assert has_t == true_b and has_f == (not true_b), (j, gidx, true_b, has_t, has_f)
            # Note FIN adds one extra step (hsStep(<= j+1, 0) <= j+1)
            hs_val = min_hs[("N", j, gidx, true_b, ("R", (), (), true_b))]
            assert hs_val <= j + 1, (j, gidx, hs_val)
            max_boundary_hs = max(max_boundary_hs, hs_val)
            checks += 1

    out_val = eval_fanin2(gates, x)[-1]
    assert out_val == layer_vals[D][out_idx]
    out_hs = min_hs[("N", B, out_idx, out_val, ("R", (), (), out_val))] if B > 0 else 0
    assert out_hs <= B + 1
    return {
        "depth": D, "slices": B, "out_val": out_val, "out_hs": out_hs,
        "max_boundary_hs": max_boundary_hs, "max_graph_verts": max_graph_verts,
        "checks": checks,
    }


def make_balanced_depth6_tree() -> list[tuple]:
    """Balanced depth-6 fan-in-2 tree with 4 inputs, AND/OR/NOT, depth=6,
    non-trivial (both True and False outputs across the 16 truth assignments)."""
    gates: list[tuple] = [("POS", 0), ("POS", 1), ("POS", 2), ("POS", 3)]  # 0..3
    # Layer 1: 4 gates (4..7)
    gates += [("AND", 0, 1), ("OR", 2, 3), ("NOT", 0), ("AND", 1, 3)]
    # Layer 2: 4 gates (8..11)
    gates += [("OR", 4, 5), ("AND", 6, 7), ("OR", 4, 7), ("NOT", 5)]
    # Layer 3: 4 gates (12..15)
    gates += [("AND", 8, 9), ("OR", 10, 11), ("AND", 8, 10), ("OR", 9, 11)]
    # Layer 4: 4 gates (16..19)
    gates += [("OR", 12, 13), ("AND", 14, 15), ("NOT", 12), ("AND", 13, 15)]
    # Layer 5: 2 gates (20..21)
    gates += [("AND", 16, 17), ("AND", 18, 19)]
    # Layer 6: 1 gate (22)
    gates += [("AND", 20, 21)]
    return gates


def check_nc2_dfs_slice_magma() -> dict:
    d4_gates = [
        ("POS", 0), ("POS", 1), ("POS", 2), ("POS", 3),
        ("AND", 0, 1), ("OR", 2, 3), ("NOT", 0), ("AND", 1, 2),
        ("OR", 4, 5), ("AND", 6, 7),
        ("NOT", 8), ("AND", 8, 9),
        ("OR", 10, 11),
    ]
    d6_gates = make_balanced_depth6_tree()
    exh_summaries = []
    for name, gates, d0 in [("depth4_d0_2", d4_gates, 2), ("depth6_d0_3", d6_gates, 3)]:
        true_c = 0
        false_c = 0
        max_out_hs = 0
        max_nv = 0
        total_checks = 0
        for mask in range(16):
            x = [bool((mask >> i) & 1) for i in range(4)]
            r = eval_sliced_dfs_magma(gates, x, d0)
            if r["out_val"]:
                true_c += 1
            else:
                false_c += 1
            max_out_hs = max(max_out_hs, r["out_hs"])
            max_nv = max(max_nv, r["max_graph_verts"])
            total_checks += r["checks"]
            assert r["out_hs"] <= r["slices"] + 1
        if name == "depth6_d0_3":
            # Concrete HS compression proof: depth = 6, B = 2, out_hs <= 3 < 6, non-constant!
            assert max_out_hs <= 3
            assert true_c > 0 and false_c > 0, (true_c, false_c)
        # Also verify overestimated D_bound = true_depth + 2 (no depth computation needed!)
        true_d = circuit_true_depth(gates)
        for mask in (0, 5, 10, 15):
            x = [bool((mask >> i) & 1) for i in range(4)]
            r_over = eval_sliced_dfs_magma(gates, x, d0, D_bound=true_d + 2)
            assert r_over["out_val"] == eval_fanin2(gates, x)[-1]
            assert r_over["out_hs"] <= r_over["slices"] + 1
        exh_summaries.append({
            "name": name, "runs": 16, "true_runs": true_c, "false_runs": false_c,
            "max_out_hs": max_out_hs, "max_graph_verts": max_nv,
            "boundary_checks": total_checks,
            "overestimated_d_bound_checked": 4,
        })

    # Seeded random unlayered fan-in-2 circuits with NOT, fan-out, duplicates, constants
    rng = random.Random(20261222)
    rand_runs = 0
    rand_checks = 0
    rand_true = 0
    rand_false = 0
    rand_max_ratio_violation = 0
    for _ in range(40):
        nvars = rng.randint(2, 4)
        # Build 4-7 layer small random DAG
        gates = [("POS", i) for i in range(nvars)] + [("C0",), ("C1",)]
        nlayers = rng.randint(4, 7)
        prev_ids = list(range(len(gates)))
        for _ in range(nlayers):
            new_ids = []
            width = rng.randint(1, 2)
            for _ in range(width):
                kind = rng.choice(["AND", "OR", "NOT"])
                if kind == "NOT":
                    gates.append(("NOT", rng.choice(prev_ids)))
                else:
                    gates.append((kind, rng.choice(prev_ids), rng.choice(prev_ids + list(range(len(gates))))))
                new_ids.append(len(gates) - 1)
            prev_ids = new_ids
        d0 = rng.choice([2, 3, 4])
        for _ in range(8):
            x = [rng.choice([False, True]) for _ in range(nvars)]
            r = eval_sliced_dfs_magma(gates, x, d0)
            rand_runs += 1
            rand_checks += r["checks"]
            if r["out_hs"] > r["slices"] + 1:
                rand_max_ratio_violation += 1
            if r["out_val"]:
                rand_true += 1
            else:
                rand_false += 1
    assert rand_max_ratio_violation == 0
    # Reviewer regression: maximal DFS vertex counts on complete binary unfoldings (H = 1..4)
    unfolding_counts = []
    for H in (1, 2, 3, 4):
        C_un = [("POS", 0), ("POS", 1), ("AND", 0, 1)] + [("AND", i, i) for i in range(2, H + 1)]
        layers_un, _, (t_un, g_un) = fl_copy_layer_circuit(C_un, H)
        _, nv_un = build_dfs_slice_graph_fl(layers_un, 0, t_un, g_un)
        sharp_bd = 3 * (3 ** (H + 1) - 1) // 2
        assert nv_un == sharp_bd, (H, nv_un, sharp_bd)
        unfolding_counts.append({"H": H, "vertices": nv_un, "exact_bound": sharp_bd})
    return {
        "exhaustive": exh_summaries,
        "complete_unfolding_dfs_counts": unfolding_counts,
        "random_circuits": 40,
        "random_runs": rand_runs,
        "random_boundary_checks": rand_checks,
        "random_true": rand_true,
        "random_false": rand_false,
    }


# --- Part 4: Bienvenu et al. (2017) skinny NDL metrics for Pi^{sq}_{A, k} ---

def check_bienvenu_ndl_metrics() -> dict:
    """Compute exact depth d, exact minimal weight nu(G), and skinny depth
    sd = 2d + ceil(log2 nu(G)) + ceil(log2 e) for the repeated-squaring
    NDL dependency DAG of R_k (k strata, each with m = ceil(log2(s^2)) squaring steps
    and 2-way recursive call per step => exact Fibonacci/power weight growth)."""
    rows = []
    for s in (4, 8, 16, 32, 64):
        m = math.ceil(math.log2(s * s))
        ks = sorted({1, 2, int(math.log2(s))})
        for k in ks:
            # In each stratum j = 1..k, the step relation S_j^{(t)} calls TWO copies of S_j^{(t-1)}
            # (transitive closure squaring: (p, q) -> exists mid: S(p, mid) & S(mid, q)),
            # and stratum j base S_j^{(0)} calls R_{j-1} twice (left & right children, or 1+1).
            # Thus exact depth d(j, t) and minimal weight nu(j, t):
            #   d(0, 0) = 0, nu(0, 0) = 1
            #   d(j, 0) = d(j-1, m) + 1, nu(j, 0) = 2 * nu(j-1, m)
            #   d(j, t) = d(j, t-1) + 1, nu(j, t) = 2 * nu(j, t-1)
            # (Plus 1 EDB atom per clause => e_Pi = 1, ceil(log2 e_Pi) = 0; even if e_Pi = 2, +1.)
            d = 0
            nu = 1
            for _j in range(1, k + 1):
                d += 1
                nu *= 2
                for _t in range(1, m + 1):
                    d += 1
                    nu *= 2
            log_nu = nu.bit_length() - 1  # exact since nu is a power of 2
            assert nu == (1 << log_nu)
            sd = 2 * d + log_nu + 0  # e_Pi = 1 (pure binary join over IDB predicates)
            log_s = math.log2(s)
            rows.append({
                "s": s, "k": k, "m_squaring": m,
                "depth": d, "log2_nu": log_nu, "skinny_depth": sd,
                "sd_over_k_log_s": round(sd / (k * log_s), 4),
                "sd_over_log2_s": round(sd / (log_s * log_s), 4),
            })
    return {"rows": rows}


# --- Part 5: General O(s^2 (k+1)) shared-skeleton DAG witnesses ---

def build_and_verify_general_dag(s: int, leaf_fn, int_fn, k_max: int) -> dict:
    """Compute exact RPairLe(A, k) via minimal-HS closure and emit a shared-skeleton
    DAG of size <= s^2 * (k_max + 1), verifying every node's local transition and HS
    without expanding trees."""
    nodes: list[dict] = []
    node_id: dict[tuple[int, int, int], int] = {}
    # (p, q, h) -> nid where h <= k_max is exact HS of the node's shared skeleton
    for (p, q), x_pair in leaf_fn().items():
        if (p, q, 0) not in node_id:
            nid = len(nodes)
            node_id[(p, q, 0)] = nid
            nodes.append({"kind": "leaf", "p": p, "q": q, "hs": 0, "x1": x_pair[0], "x2": x_pair[1]})

    # Stratify by HS h = 1..k_max: a node at HS = h combines (l, r) with hs_step(hl, hr) == h
    by_h: dict[int, list[tuple[int, int, int]]] = {0: list(node_id.keys())}
    for h in range(1, k_max + 1):
        new_h: list[tuple[int, int, int]] = []
        # Iterate pairs of lower/equal levels; keep only first-discovered (p, q, h)
        # Note: equal-level (h-1, h-1) produces h; then (h, <h) and (<h, h) stay at h.
        # BFS/worklist for level h:
        queue: list[tuple[int, int, int]] = []
        for (p1, q1, h1) in by_h.get(h - 1, ()):
            for (p2, q2, h2) in by_h.get(h - 1, ()):
                for (x1, x2, np, nq) in int_fn(p1, p2, q1, q2):
                    key = (np, nq, h)
                    if key not in node_id:
                        nid = len(nodes)
                        node_id[key] = nid
                        nodes.append({
                            "kind": "node", "p": np, "q": nq, "hs": h,
                            "left": node_id[(p1, q1, h1)], "right": node_id[(p2, q2, h2)],
                            "x1": x1, "x2": x2,
                        })
                        new_h.append(key)
                        queue.append(key)
        qi = 0
        while qi < len(queue):
            p1, q1, h1 = queue[qi]
            qi += 1
            for h2 in range(h):
                for (p2, q2, _) in by_h.get(h2, ()):
                    for (x1, x2, np, nq) in int_fn(p1, p2, q1, q2):
                        key = (np, nq, h)
                        if key not in node_id:
                            nid = len(nodes)
                            node_id[key] = nid
                            nodes.append({
                                "kind": "node", "p": np, "q": nq, "hs": h,
                                "left": node_id[(p1, q1, h1)], "right": node_id[(p2, q2, h2)],
                                "x1": x1, "x2": x2,
                            })
                            new_h.append(key)
                            queue.append(key)
                    for (x1, x2, np, nq) in int_fn(p2, p1, q2, q1):
                        key = (np, nq, h)
                        if key not in node_id:
                            nid = len(nodes)
                            node_id[key] = nid
                            nodes.append({
                                "kind": "node", "p": np, "q": nq, "hs": h,
                                "left": node_id[(p2, q2, h2)], "right": node_id[(p1, q1, h1)],
                                "x1": x1, "x2": x2,
                            })
                            new_h.append(key)
                            queue.append(key)
        by_h[h] = new_h

    # Verify every DAG node strictly locally (acyclicity, transitions, exact HS)
    for nid, nd in enumerate(nodes):
        if nd["kind"] == "leaf":
            assert nd["hs"] == 0
        else:
            lid, rid = nd["left"], nd["right"]
            assert lid < nid and rid < nid
            l, r = nodes[lid], nodes[rid]
            assert nd["hs"] == hs_step(l["hs"], r["hs"])
            outs = int_fn(l["p"], r["p"], l["q"], r["q"])
            assert (nd["x1"], nd["x2"], nd["p"], nd["q"]) in outs

    assert len(nodes) <= s * s * (k_max + 1)
    return {"dag_nodes": len(nodes), "bound": s * s * (k_max + 1), "pairs_covered": len({(nd["p"], nd["q"]) for nd in nodes})}


def check_dag_witness_general() -> dict:
    # 1. Random 3- and 4-state total deterministic automata (10 each)
    rng = random.Random(20261223)
    max_ratio = 0.0
    tested = 0
    for s in (3, 4):
        for _ in range(10):
            syms = 2
            lmap = [rng.randrange(s) for _ in range(syms)]
            imap = [[[rng.randrange(s) for _ in range(syms)] for _ in range(s)] for _ in range(s)]

            def leaf_fn(lmap=lmap):
                d = {}
                for x1, p in enumerate(lmap):
                    for x2, q in enumerate(lmap):
                        d.setdefault((p, q), (x1, x2))
                return d

            def int_fn(p1, p2, q1, q2, imap=imap):
                res = []
                for x1 in range(syms):
                    np = imap[p1][p2][x1]
                    for x2 in range(syms):
                        nq = imap[q1][q2][x2]
                        res.append((x1, x2, np, nq))
                return res

            k_max = min(5, s * (s + 1) // 2)
            r = build_and_verify_general_dag(s, leaf_fn, int_fn, k_max)
            max_ratio = max(max_ratio, r["dag_nodes"] / r["bound"])
            tested += 1
    return {"random_automata_tested": tested, "max_dag_size_ratio_to_s2k": round(max_ratio, 4)}


# --- Part 6: Bug A regression — Reachable dead-state padding & alphabet padding ---

def _all_shapes(n_leaves: int) -> list:
    if n_leaves == 1:
        return [("L",)]
    res = []
    for left_k in range(1, n_leaves):
        for ls in _all_shapes(left_k):
            for rs in _all_shapes(n_leaves - left_k):
                res.append(("N", ls, rs))
    return res


def _shape_hs(sh) -> int:
    if sh[0] == "L":
        return 0
    return hs_step(_shape_hs(sh[1]), _shape_hs(sh[2]))


def _shape_paths(sh) -> list[tuple[int, ...]]:
    if sh[0] == "L":
        return [()]
    res = [()]
    for p in _shape_paths(sh[1]):
        res.append((0,) + p)
    for p in _shape_paths(sh[2]):
        res.append((1,) + p)
    return res


def _shape_left_depth(sh) -> int:
    if sh[0] == "L":
        return 0
    return 1 + _shape_left_depth(sh[1])


def _shape_assign_trees(sh, syms: tuple):
    if sh[0] == "L":
        for x in syms:
            yield ("L", x)
    else:
        for lt in _shape_assign_trees(sh[1], syms):
            for rt in _shape_assign_trees(sh[2], syms):
                for x in syms:
                    yield ("N", x, lt, rt)


def _eval_tree_u(leaf_u, int_u, t):
    if t[0] == "L":
        return leaf_u(t[1])
    return int_u(_eval_tree_u(leaf_u, int_u, t[2]), _eval_tree_u(leaf_u, int_u, t[3]), t[1])


def _eval_tree_m(leaf_u, leaf_m, int_u, int_m, t, p):
    if t[0] == "L":
        return leaf_m(t[1]) if p == () else leaf_u(t[1])
    if p == ():
        return int_m(_eval_tree_u(leaf_u, int_u, t[2]), _eval_tree_u(leaf_u, int_u, t[3]), t[1])
    if p[0] == 0:
        return int_u(_eval_tree_m(leaf_u, leaf_m, int_u, int_m, t[2], p[1:]), _eval_tree_u(leaf_u, int_u, t[3]), t[1])
    return int_u(_eval_tree_u(leaf_u, int_u, t[2]), _eval_tree_m(leaf_u, leaf_m, int_u, int_m, t[3], p[1:]), t[1])


def _ans_tables_symbolic(states: list, syms: list, leaf_u, leaf_m, int_u, int_m, out_fn, sh) -> set[tuple]:
    """Exact symbolic set of all single-mark answer tables on fixed skeleton sh,
    tracking (eval_u, {path: eval_m}) tuples without expanding |syms|^|sh| trees."""
    paths = _shape_paths(sh)

    def rec(s) -> set[tuple]:
        if s[0] == "L":
            res = set()
            for x in syms:
                res.add((leaf_u(x), (leaf_m(x),)))
            return res
        lset = rec(s[1])
        rset = rec(s[2])
        l_len = len(next(iter(lset))[1])
        res = set()
        for (lu, lm) in lset:
            for (ru, rm) in rset:
                for x in syms:
                    u = int_u(lu, ru, x)
                    hm = int_m(lu, ru, x)
                    l_ms = tuple(int_u(m, ru, x) for m in lm)
                    r_ms = tuple(int_u(lu, m, x) for m in rm)
                    res.add((u, (hm,) + l_ms + r_ms))
        return res

    raw = rec(sh)
    assert all(len(ms) == len(paths) for (_, ms) in raw)
    return {(out_fn(u),) + tuple(out_fn(m) for m in ms) for (u, ms) in raw}


def _rpair_le(states: list, syms: list, leaf_u, int_u, k_max: int) -> dict[int, set[tuple]]:
    r0 = {(leaf_u(x1), leaf_u(x2)) for x1 in syms for x2 in syms}
    by_k = {0: r0}
    for k in range(1, k_max + 1):
        prev = by_k[k - 1]
        cur = set(prev)
        changed = True
        while changed:
            changed = False
            new_pairs = set()
            for (l1, l2) in cur:
                for (r1, r2) in prev:
                    for x1 in syms:
                        for x2 in syms:
                            p = (int_u(l1, r1, x1), int_u(l2, r2, x2))
                            if p not in cur:
                                new_pairs.add(p)
                            p2 = (int_u(r1, l1, x1), int_u(r2, l2, x2))
                            if p2 not in cur:
                                new_pairs.add(p2)
            if new_pairs:
                cur |= new_pairs
                changed = True
        by_k[k] = cur
    return by_k


def _has_8track_spine_template(states: list, syms: list, leaf_u, leaf_m, int_u, int_m, out_fn) -> bool:
    """Exact general 8-track repeatable single-mark spine template checker
    matching 05g Theorem 2(3) and 05h Theorem F (for unbounded HS)."""
    # 1. R_pair (least fixed point)
    rpair = {(leaf_u(x1), leaf_u(x2)) for x1 in syms for x2 in syms}
    changed = True
    while changed:
        changed = False
        add = set()
        for (l1, l2) in rpair:
            for (r1, r2) in rpair:
                for x1 in syms:
                    for x2 in syms:
                        p = (int_u(l1, r1, x1), int_u(l2, r2, x2))
                        if p not in rpair:
                            add.add(p)
        if add:
            rpair |= add
            changed = True
    qreach = {p for (p, q) in rpair if p == q}

    # 2. Q_sep (reverse reachability from disagreeing outputs using Q_reach side branches)
    qsep = {(a, b) for a in states for b in states if out_fn(a) != out_fn(b)}
    changed = True
    while changed:
        changed = False
        add = set()
        for a in states:
            for b in states:
                if (a, b) in qsep:
                    continue
                for r in qreach:
                    for x in syms:
                        if (int_u(a, r, x), int_u(b, r, x)) in qsep or (int_u(r, a, x), int_u(r, b, x)) in qsep:
                            add.add((a, b))
                            break
                    if (a, b) in add:
                        break
        if add:
            qsep |= add
            changed = True

    # 3. R_mark = {(u0, u1, m0, m1): same-shape single-mark pair}
    rmark = {(leaf_u(x1), leaf_u(x2), leaf_m(x1), leaf_m(x2)) for x1 in syms for x2 in syms}
    for (l0, l1) in rpair:
        for (r0, r1) in rpair:
            for x0 in syms:
                for x1 in syms:
                    rmark.add((int_u(l0, r0, x0), int_u(l1, r1, x1), int_m(l0, r0, x0), int_m(l1, r1, x1)))
    changed = True
    while changed:
        changed = False
        add = set()
        for (u0, u1, m0, m1) in rmark:
            for (r0, r1) in rpair:
                for x0 in syms:
                    for x1 in syms:
                        t1 = (int_u(u0, r0, x0), int_u(u1, r1, x1), int_u(m0, r0, x0), int_u(m1, r1, x1))
                        if t1 not in rmark:
                            add.add(t1)
                        t2 = (int_u(r0, u0, x0), int_u(r1, u1, x1), int_u(r0, m0, x0), int_u(r1, m1, x1))
                        if t2 not in rmark:
                            add.add(t2)
        if add:
            rmark |= add
            changed = True

    # 4. 8-track spine template BFS for each (s, t0, t1) in Q_reach x Q_sep
    # Track: (w0_s, w0_t0, w0_t1, w1_s, w1_t0, w1_t1, m0, m1, used_mark)
    from collections import deque
    for s in qreach:
        for (t0, t1) in qsep:
            start = (s, t0, t1, s, t0, t1, s, s, False)
            goal = (s, t0, t1, s, t0, t1, t0, t1, True)
            vis = {start}
            q = deque([start])
            while q:
                st = q.popleft()
                if st == goal:
                    return True
                a0, b0, c0, a1, b1, c1, m0, m1, used = st
                # Unmarked step with side pair (r0, r1) in R_pair, left or right hole
                for (r0, r1) in rpair:
                    for x0 in syms:
                        for x1 in syms:
                            for side in (0, 1):
                                if side == 0:
                                    ns = (
                                        int_u(a0, r0, x0), int_u(b0, r0, x0), int_u(c0, r0, x0),
                                        int_u(a1, r1, x1), int_u(b1, r1, x1), int_u(c1, r1, x1),
                                        int_u(m0, r0, x0), int_u(m1, r1, x1), used,
                                    )
                                else:
                                    ns = (
                                        int_u(r0, a0, x0), int_u(r0, b0, x0), int_u(r0, c0, x0),
                                        int_u(r1, a1, x1), int_u(r1, b1, x1), int_u(r1, c1, x1),
                                        int_u(r0, m0, x0), int_u(r1, m1, x1), used,
                                    )
                                if ns not in vis:
                                    vis.add(ns)
                                    q.append(ns)
                                if not used:
                                    if side == 0:
                                        nm = (
                                            int_u(a0, r0, x0), int_u(b0, r0, x0), int_u(c0, r0, x0),
                                            int_u(a1, r1, x1), int_u(b1, r1, x1), int_u(c1, r1, x1),
                                            int_m(m0, r0, x0), int_m(m1, r1, x1), True,
                                        )
                                    else:
                                        nm = (
                                            int_u(r0, a0, x0), int_u(r0, b0, x0), int_u(r0, c0, x0),
                                            int_u(r1, a1, x1), int_u(r1, b1, x1), int_u(r1, c1, x1),
                                            int_m(r0, m0, x0), int_m(r1, m1, x1), True,
                                        )
                                    if nm not in vis:
                                        vis.add(nm)
                                        q.append(nm)
                # Side-branch mark step with (r0, r1, mr0, mr1) in R_mark
                if not used:
                    for (r0, r1, mr0, mr1) in rmark:
                        for x0 in syms:
                            for x1 in syms:
                                for side in (0, 1):
                                    if side == 0:
                                        nm = (
                                            int_u(a0, r0, x0), int_u(b0, r0, x0), int_u(c0, r0, x0),
                                            int_u(a1, r1, x1), int_u(b1, r1, x1), int_u(c1, r1, x1),
                                            int_u(m0, mr0, x0), int_u(m1, mr1, x1), True,
                                        )
                                    else:
                                        nm = (
                                            int_u(r0, a0, x0), int_u(r0, b0, x0), int_u(r0, c0, x0),
                                            int_u(r1, a1, x1), int_u(r1, b1, x1), int_u(r1, c1, x1),
                                            int_u(mr0, m0, x0), int_u(mr1, m1, x1), True,
                                        )
                                    if nm not in vis:
                                        vis.add(nm)
                                        q.append(nm)
    return False


def _make_gen_aut(S: list[str], op_dict: dict, B: set[str], t: str, pad_states: int = 0, pad_alpha: int = 0):
    orig_states = [("E", s) for s in S] + ["L", "V", "W", "A", "D"]
    orig_syms = [("E", s) for s in S] + ["V", "W", "A", "D"]
    states = orig_states + [("PD", i) for i in range(pad_states)]
    syms = orig_syms + [("PX", i) for i in range(pad_states)] + [("AX", i) for i in range(pad_alpha)]

    def proj_s(q):
        return "D" if (isinstance(q, tuple) and q[0] == "PD") else q

    def proj_x(x):
        return "D" if (isinstance(x, tuple) and x[0] in ("PX", "AX")) else x

    def step_u_orig(ql, qr, x):
        if ql == "L" and qr == "L":
            if isinstance(x, tuple) and x[0] == "E" and x[1] in B:
                return x
            return "V"
        if ql == "L" and qr == "V":
            return "D" if x == "V" else x
        if ql == "V" and qr == "V":
            return "V"
        if isinstance(ql, tuple) and ql[0] == "E" and isinstance(qr, tuple) and qr[0] == "E":
            return ("E", op_dict[(ql[1], qr[1])])
        if ql in ("W", "A") and (qr == "V" or qr == ("E", t)):
            return ql
        return "D"

    def leaf_u(_x):
        return "L"

    def leaf_m(_x):
        return "D"

    def int_u(ql, qr, x):
        if ql == "L" and qr == "V" and isinstance(x, tuple) and x[0] == "PX":
            return ("PD", x[1])
        return step_u_orig(proj_s(ql), proj_s(qr), proj_x(x))

    def int_m(ql, qr, _x):
        return "A" if (proj_s(ql) == "W" and proj_s(qr) == "V") else "D"

    def out_fn(q):
        return proj_s(q) == "A"

    def witness_tree(q):
        if q == "L":
            return ("L", "V")
        tv = ("N", "V", ("L", "V"), ("L", "V"))
        if q == "V":
            return tv
        if isinstance(q, tuple) and q[0] == "PD":
            return ("N", ("PX", q[1]), ("L", "V"), tv)
        return ("N", q, ("L", "V"), tv)

    return states, syms, leaf_u, leaf_m, int_u, int_m, out_fn, witness_tree


def check_bug_a_reachable_padding() -> dict:
    # Small GEN instances: positive (a*a = b in <{a}>) and negative (b not in <{a}>)
    S = ["a", "b"]
    op_pos = {("a", "a"): "b", ("a", "b"): "b", ("b", "a"): "b", ("b", "b"): "b"}
    op_neg = {("a", "a"): "a", ("a", "b"): "a", ("b", "a"): "a", ("b", "b"): "a"}
    shapes = []
    for nl in range(1, 6):  # 1+1+2+5+14 = 23 full binary shapes
        shapes.extend(_all_shapes(nl))
    assert len(shapes) == 23

    checked_configs = []
    for label, op_d, is_pos in [("gen_yes", op_pos, True), ("gen_no", op_neg, False)]:
        base = _make_gen_aut(S, op_d, {"a"}, "b", pad_states=0, pad_alpha=0)
        b_states, b_syms, b_lu, b_lm, b_iu, b_im, b_out, b_wit = base
        base_tables = {sh: _ans_tables_symbolic(b_states, b_syms, b_lu, b_lm, b_iu, b_im, b_out, sh) for sh in shapes}
        base_rk = _rpair_le(b_states, b_syms, b_lu, b_iu, 2)
        orig_set = set(b_states)
        max_no_tables = max(len(ts) for ts in base_tables.values())
        if not is_pos:
            assert max_no_tables <= 3
        # Check PadState and PadAlpha configurations
        for p_st, p_al in [(1, 0), (4, 0), (0, 2), (2, 2)]:
            aut = _make_gen_aut(S, op_d, {"a"}, "b", pad_states=p_st, pad_alpha=p_al)
            st, sy, lu, lm, iu, im, out, wit = aut
            # Verify ALL states (including all padded dead states) have <= 5-node witness
            max_wit_sz = 0
            for q in st:
                wt = wit(q)
                def _sz(tr):
                    return 1 if tr[0] == "L" else 1 + _sz(tr[2]) + _sz(tr[3])
                sz = _sz(wt)
                assert sz <= 5 and _eval_tree_u(lu, iu, wt) == q, (label, p_st, p_al, q, sz)
                max_wit_sz = max(max_wit_sz, sz)
            # Exhaustive answer-table set invariance across all 23 shapes (1..5 leaves)
            for sh in shapes:
                ptables = _ans_tables_symbolic(st, sy, lu, lm, iu, im, out, sh)
                assert ptables == base_tables[sh], (label, p_st, p_al, sh)
            # Verify R_k invariance on original state pairs for k = 0, 1, 2
            prk = _rpair_le(st, sy, lu, iu, 2)
            for k in (0, 1, 2):
                restricted = {p for p in prk[k] if p[0] in orig_set and p[1] in orig_set}
                assert restricted == base_rk[k], (label, p_st, p_al, k)
            checked_configs.append({
                "instance": label, "pad_states": p_st, "pad_alpha": p_al,
                "num_states": len(st), "num_syms": len(sy),
                "max_witness_size": max_wit_sz, "shapes_checked": len(shapes),
                "max_tables": max_no_tables,
            })

    # Verify pure-integer gamma-padding arithmetic (no real log-power rounding in FL):
    # d_0 = ceil(log2 N), D = a * d_0^(c+1), B = a * d_0^c, N >= 4 => d_0 <= (3/2) log2 N,
    # K = ceil(((a * (3/2)^c + 4) / gamma)^(1/c)) + 1.
    gamma_checks = []
    for gamma, a_const, c_exp in [(1.0, 2, 1), (0.5, 2, 1), (0.25, 3, 1), (0.1, 2, 1), (0.5, 2, 2)]:
        K = math.ceil(((a_const * (1.5 ** c_exp) + 4.0) / gamma) ** (1.0 / c_exp)) + 1
        for N in (4, 8, 16, 64, 256):
            d0 = (N - 1).bit_length()
            assert (1 << (d0 - 1)) < N <= (1 << d0)
            D_int = a_const * (d0 ** (c_exp + 1))
            B_slices = a_const * (d0 ** c_exp)
            assert D_int == B_slices * d0
            k_need = B_slices + 3
            n_padded = (N ** K) + 1  # explicit encoding length strictly exceeds N^K
            k_budget = math.floor(gamma * (math.log2(n_padded) ** c_exp))
            assert k_need <= k_budget, (gamma, a_const, c_exp, K, N, k_need, k_budget)
            gamma_checks.append({
                "gamma": gamma, "a": a_const, "c": c_exp, "K": K,
                "N": N, "d0": d0, "B_slices": B_slices, "k_need": k_need, "k_budget": k_budget,
            })

    # Reviewer regression 1: 3-node cherry vs 5-node comb for V generation
    leaf_sh = ("L",)
    cherry_sh = ("N", leaf_sh, leaf_sh)
    comb5_sh = ("N", leaf_sh, cherry_sh)
    for pad in (0, 2):
        _, alphabet, lu, _, iu, *_ = _make_gen_aut(["a"], {("a", "a"): "a"}, {"a"}, "a", pad_states=pad)
        for sh in (cherry_sh, comb5_sh):
            roots = {_eval_tree_u(lu, iu, tr) for tr in _shape_assign_trees(sh, tuple(alphabet))}
            assert (("E", "a") in roots) and (("V" in roots) == (sh == cherry_sh))

    # Reviewer regression 2: B = 1 two-guarded-edge graph (v0 -> v1 -> v2, guarded by u)
    # Magma HS is 2 = B + 1, whereas same-shape (v2, V) first appears at HS = 3 = B + 2!
    Sg = ["bot", "u", "v0", "v1", "v2", "g0", "g1", "w0", "w1"]
    base_g = {"u", "v0", "g0", "g1"}
    op_g = {(a, b): "bot" for a in Sg for b in Sg}
    op_g.update({("g0", "u"): "w0", ("g1", "u"): "w1", ("v0", "w0"): "v1", ("v1", "w1"): "v2"})
    guarded_hs_results = {}
    for pad in (0, 2):
        Qg, alg, lug, _, iug, *_ = _make_gen_aut(Sg, op_g, base_g, "v2", pad_states=pad)
        img = {(a, b): frozenset(iug(a, b, x) for x in alg) for a in Qg for b in Qg}
        def comb_set(ls, rs):
            return frozenset.union(*(img[a, b] for a in ls for b in rs))
        sh_sets = {frozenset(lug(x) for x in alg)}
        found = []
        for _h in range(1, 5):
            lower = sh_sets.copy()
            while True:
                ext = sh_sets | {comb_set(x, y) for a in sh_sets for b in lower for x, y in ((a, b), (b, a))}
                if ext == sh_sets:
                    break
                sh_sets = ext
            found.append(any(("E", "v2") in X and "V" in X for X in sh_sets))
        assert found == [False, False, True, True], (pad, found)
        guarded_hs_results[f"pad_{pad}"] = found

    # Reviewer regression 3: repeated left spine (5-node W base + 7-node cherry-lifted side, m = 1..5)
    side7_sh = ("N", cherry_sh, cherry_sh)
    base5_sh = ("N", leaf_sh, cherry_sh)
    spine_counts = {}
    for label, op_d, expected_cnts in [
        ("gen_yes", op_pos, [3, 5, 9, 17, 33]),
        ("gen_no", op_neg, [3, 3, 3, 3, 3]),
    ]:
        for p_st, p_al in [(0, 0), (2, 0), (0, 3), (2, 2)]:
            st, sy, lu, lm, iu, im, out, _ = _make_gen_aut(S, op_d, {"a"}, "b", pad_states=p_st, pad_alpha=p_al)
            cur_sh = base5_sh
            cnts = []
            for _m in range(1, 6):
                cur_sh = ("N", cur_sh, side7_sh)
                cnts.append(len(_ans_tables_symbolic(st, sy, lu, lm, iu, im, out, cur_sh)))
            assert cnts == expected_cnts, (label, p_st, p_al, cnts, expected_cnts)
            spine_counts[f"{label}_ps{p_st}_pa{p_al}"] = cnts

    return {
        "configs": checked_configs,
        "gamma_arithmetic_checks": len(gamma_checks),
        "gamma_sample": gamma_checks[:5],
        "cherry_vs_comb5_checked": True,
        "two_guarded_edges_pair_hs_1_to_4": guarded_hs_results,
        "repeated_spine_m1_to_5": spine_counts,
    }


# --- Part 7: Bug B regression — Theta(log N) counterexamples A_first1 & A_ge1 ---

def check_bug_b_log_counterexamples() -> dict:
    # 1. A_first1: binary {0,1}, 5 states {L,Z,O,Y,D}, "is marked node the first 1?"
    f1_states = ["L", "Z", "O", "Y", "D"]
    f1_syms = [0, 1]

    def f1_lu(_x):
        return "L"

    def f1_lm(_x):
        return "D"

    def f1_iu(ql, qr, x):
        if ql in ("L", "Z") and qr == "L":
            return "O" if x == 1 else "Z"
        if ql in ("O", "Y") and qr == "L":
            return ql
        return "D"

    def f1_im(ql, qr, x):
        return "Y" if (ql in ("L", "Z") and qr == "L" and x == 1) else "D"

    def f1_out(q):
        return q == "Y"

    # 2. A_ge1: binary {0,1}, 5 states, "is marked node at or after the first 1?"
    def ge1_im(ql, qr, x):
        if (ql in ("L", "Z") and qr == "L" and x == 1) or (ql == "O" and qr == "L"):
            return "Y"
        return "D"

    # 3. A_first1_reach: all 5 states reachable in <= 3 nodes via extra symbols {2='y', 3='d'}
    f1r_syms = [0, 1, 2, 3]

    def f1r_iu(ql, qr, x):
        if ql == "L" and qr == "L":
            if x == 2:
                return "Y"
            if x == 3:
                return "D"
            return "O" if x == 1 else "Z"
        if x in (0, 1):
            return f1_iu(ql, qr, x)
        return "D"

    def f1r_im(ql, qr, x):
        return f1_im(ql, qr, x) if x in (0, 1) else "D"

    # Verify all-state <= 3-node reachability of A_first1_reach
    f1r_wits = {
        "L": ("L", 0),
        "Z": ("N", 0, ("L", 0), ("L", 0)),
        "O": ("N", 1, ("L", 0), ("L", 0)),
        "Y": ("N", 2, ("L", 0), ("L", 0)),
        "D": ("N", 3, ("L", 0), ("L", 0)),
    }
    for q, tr in f1r_wits.items():
        sz = 1 if tr[0] == "L" else 3
        assert sz <= 3 and _eval_tree_u(f1_lu, f1r_iu, tr) == q

    # Construct leftComb(m) for m = 1..10 (HS = 1, size = 2m + 1)
    def make_comb(m: int):
        sh = ("L",)
        for _ in range(m):
            sh = ("N", sh, ("L",))
        return sh

    comb_results = {}
    for name, syms, iu, im, extra in [
        ("A_first1", f1_syms, f1_iu, f1_im, 1),
        ("A_ge1", f1_syms, f1_iu, ge1_im, 1),
        ("A_first1_reach", f1r_syms, f1r_iu, f1r_im, 2),
    ]:
        counts = []
        for m in range(1, 11):
            sh = make_comb(m)
            assert _shape_hs(sh) == 1
            tables = _ans_tables_symbolic(f1_states, syms, f1_lu, f1_lm, iu, im, f1_out, sh)
            assert len(tables) == m + extra, (name, m, len(tables), m + extra)
            counts.append(len(tables))
        # Also verify exhaustive 2^m enumeration on m = 1..6 for binary automata
        if len(syms) == 2:
            for m in range(1, 7):
                sh = make_comb(m)
                paths = _shape_paths(sh)
                bruteforce = set()
                for t in _shape_assign_trees(sh, tuple(syms)):
                    row = (f1_out(_eval_tree_u(f1_lu, iu, t)),) + tuple(
                        f1_out(_eval_tree_m(f1_lu, f1_lm, iu, im, t, p)) for p in paths
                    )
                    bruteforce.add(row)
                assert len(bruteforce) == m + 1
        comb_results[name] = counts

    # Exhaustive check across ALL 23 full binary shapes with 1..5 leaves (including HS = 2)
    shapes = []
    for nl in range(1, 6):
        shapes.extend(_all_shapes(nl))
    shape_bounds_ok = {}
    for name, syms, iu, im, extra in [
        ("A_first1", f1_syms, f1_iu, f1_im, 1),
        ("A_ge1", f1_syms, f1_iu, ge1_im, 1),
        ("A_first1_reach", f1r_syms, f1r_iu, f1r_im, 2),
    ]:
        max_excess = -10**9
        for sh in shapes:
            tables = _ans_tables_symbolic(f1_states, syms, f1_lu, f1_lm, iu, im, f1_out, sh)
            bound = _shape_left_depth(sh) + extra
            assert len(tables) <= bound, (name, sh, len(tables), bound)
            max_excess = max(max_excess, len(tables) - bound)
        shape_bounds_ok[name] = {"shapes_checked": len(shapes), "max_count_minus_bound": max_excess}

    # Exact general 8-track spine template check (must be False on all 3 counterexamples!)
    t_f1 = _has_8track_spine_template(f1_states, f1_syms, f1_lu, f1_lm, f1_iu, f1_im, f1_out)
    t_ge1 = _has_8track_spine_template(f1_states, f1_syms, f1_lu, f1_lm, f1_iu, ge1_im, f1_out)
    t_f1r = _has_8track_spine_template(f1_states, f1r_syms, f1_lu, f1_lm, f1r_iu, f1r_im, f1_out)
    assert not t_f1 and not t_ge1 and not t_f1r

    # Sanity control: positive 3-state INDEX automaton MUST return True!
    idx_states = ["W", "Y", "D"]
    idx_syms = [0, 1]
    idx_lu = lambda _x: "W"
    idx_lm = lambda _x: "D"
    idx_iu = lambda ql, qr, _x: ql if (ql in ("W", "Y") and qr == "W") else "D"
    idx_im = lambda ql, qr, x: "Y" if (ql == "W" and qr == "W" and x == 1) else "D"
    idx_out = lambda q: q == "Y"
    t_ctrl = _has_8track_spine_template(idx_states, idx_syms, idx_lu, idx_lm, idx_iu, idx_im, idx_out)
    assert t_ctrl is True

    return {
        "leftComb_table_counts_m1_to_10": comb_results,
        "all_23_shapes_upper_bound": shape_bounds_ok,
        "has_8track_template": {
            "A_first1": t_f1, "A_ge1": t_ge1, "A_first1_reach": t_f1r,
            "control_index_3state": t_ctrl,
        },
        "a_first1_reach_all_states_le_3": True,
    }


def audit() -> dict:
    return {
        "coprime_pascal": check_coprime_pascal(),
        "ac_magma": check_ac_magma(),
        "nc2_dfs_slice_magma": check_nc2_dfs_slice_magma(),
        "bienvenu_ndl_metrics": check_bienvenu_ndl_metrics(),
        "dag_witness_general": check_dag_witness_general(),
        "bug_a_reachable_padding": check_bug_a_reachable_padding(),
        "bug_b_log_counterexamples": check_bug_b_log_counterexamples(),
    }


if __name__ == "__main__":
    import json
    from pathlib import Path
    out = audit()
    blob = (json.dumps(out, ensure_ascii=False, allow_nan=False, sort_keys=True, separators=(",", ":")) + "\n").encode("utf8")
    dest = Path(__file__).resolve().parent.parent / "data" / "bounded_witness.json"
    dest.write_bytes(blob)
    print(f"Wrote {dest} ({len(blob)} bytes)")
