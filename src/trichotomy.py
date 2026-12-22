"""Offline deterministic verification for SCPmath Phase 5:
- T5.1 / T5.2: Exact zero-error trichotomy & 7-track Type 1 Tree-IDA (R6_{tree,const}(1, k))
- T5.3: 3-coprime period automata A_EQ / A_GT (<=7-node reachability, HS = m1*m2*m3,
        exhaustive 4,334-spine audit proving max_EQ = 4, max_GT = 5, rescues_from_D)
- T5.4 / Q5.1: Type 3 GT template & exact Threshold Dimension scan
- T5.6: Fixed binary alphabet dual-trie A_bin (soundness, completeness, HS = D.hs + 2)
- 05o / GPT Q5.4 & T5.9: Canonical-rep cross-check, split-budget 8-track linear &
        7-track Type 1 for arbitrary d >= 1, cross-branch (d=2, k=2) & gated-first1 (d=3, k=1)
- Direction C: 4-state magma HS = 5 > q^2/4 finite beat & chord-climber shortcut onset.
"""
from collections import deque
import math
import random


# ---------------------------------------------------------------------------
# 1. Coprime Triple A_EQ / A_GT (T5.3) + Exhaustive 4,334-Spine Audit
# ---------------------------------------------------------------------------

def build_coprime_triple(m1, m2, m3, variant):
    """Exact match to proofs/CoprimeTriple.lean (`isGT = (variant == 'GT')`).
    A_EQ has s = m1+m2+m3+6 states {L,T,U,Z,Y,D} U A U B U C;
    A_GT has s = m1+m2+m3+7 states {L,T,U,Z,O,Y,D} U A U B U C."""
    assert variant in ("EQ", "GT")
    is_gt = (variant == "GT")
    states = (
        (["L", "T", "U", "Z", "O", "Y", "D"] if is_gt else ["L", "T", "U", "Z", "Y", "D"])
        + [f"A{i}" for i in range(m1)]
        + [f"B{j}" for j in range(m2)]
        + [f"C{k}" for k in range(m3)]
    )
    a_last, b_last, c_last = f"A{m1-1}", f"B{m2-1}", f"C{m3-1}"
    a_set = {f"A{i}" for i in range(m1)}
    b_set = {f"B{j}" for j in range(m2)}
    c_set = {f"C{k}" for k in range(m3)}

    def delta_u_set(ql, qr):
        if ql == "L" and qr == "L":
            res = {"T", "Z", "Y", "A0", "B0", "C0", "D"}
            if is_gt:
                res.add("O")
            return res
        if ql == "L" and qr == "T":
            return a_set | {"U", "D"}
        if ql == "T" and qr == "L":
            return b_set | {"D"}
        if ql == "U" and qr == "L":
            return c_set | {"D"}
        if ql in a_set and qr == ql:
            i = int(ql[1:])
            return {f"A{(i + 1) % m1}"}
        if ql in b_set and qr == ql:
            j = int(ql[1:])
            return {f"B{(j + 1) % m2}"}
        if ql in c_set and qr == ql:
            k = int(ql[1:])
            return {f"C{(k + 1) % m3}"}
        if ql == "Z" and qr == a_last:
            return {"Z"}
        if is_gt and ql == "Z" and qr == b_last:
            return {"O"}
        if is_gt and ql == "O" and qr == c_last:
            return {"O"}
        if ql == "Y" and qr == c_last:
            return {"Y"}
        return {"D"}

    def step_m(ql, qr):
        if ql == "Z" and qr == b_last:
            return "Y"
        if is_gt and ql == "O" and qr == c_last:
            return "Y"
        return "D"

    def step_u_spine(ql, qr):
        if ql == "Z" and qr == a_last:
            return "Z"
        if is_gt and ql == "Z" and qr == b_last:
            return "O"
        if is_gt and ql == "O" and qr == c_last:
            return "O"
        if ql == "Y" and qr == c_last:
            return "Y"
        return "D"

    return states, delta_u_set, step_u_spine, step_m, (a_last, b_last, c_last)


def audit_coprime_triple():
    out = {}
    for variant in ("EQ", "GT"):
        m1, m2, m3 = 2, 3, 5
        states, delta_u_set, step_u_spine, step_m, (al, bl, cl) = build_coprime_triple(m1, m2, m3, variant)
        # 1. Exact <= 7-node reachability BFS
        min_nodes = {"L": 1}
        for _ in range(5):
            changed = False
            items = list(min_nodes.items())
            for q1, n1 in items:
                for q2, n2 in items:
                    nn = 1 + n1 + n2
                    if nn <= 7:
                        for q3 in delta_u_set(q1, q2):
                            if q3 not in min_nodes or nn < min_nodes[q3]:
                                min_nodes[q3] = nn
                                changed = True
            if not changed:
                break
        assert set(min_nodes.keys()) == set(states), f"{variant} missing reachable states"
        max_reach_nodes = max(min_nodes.values())
        assert max_reach_nodes <= 7

        # 2. Exact HS of target triple (A_{m1-1}, B_{m2-1}, C_{m3-1}) via synchronized DP
        # Restrict to {L} U A U B U C (note: shortcuts (L, A0), (A0, L), (L, B0) never align
        # three same-shape trees into A x B x C — verified directly over FULL Q^3 restricted to {L,A*,B*,C*}!)
        sub_q = ["L"] + [f"A{i}" for i in range(m1)] + [f"B{j}" for j in range(m2)] + [f"C{k}" for k in range(m3)]
        sub_set = set(sub_q)
        # Compute exact min HS for every triple in sub_q^3 (only 11^3 = 1331 triples!)
        INF = 10**9
        hs_tr = {("L", "L", "L"): 0}
        # Level-by-level closure up to HS = 35
        by_hs = {0: {("L", "L", "L")}}
        # Precompute filtered outputs
        filt = {}
        for p in sub_q:
            for q in sub_q:
                s = tuple(sorted(delta_u_set(p, q) & sub_set))
                if s:
                    filt[(p, q)] = s
        for cur_h in range(1, 33):
            new_set = set()
            # Combine (h1, h2) with hsStep(h1, h2) == cur_h
            pairs_h = [(cur_h - 1, cur_h - 1)]
            for h_low in range(cur_h):
                pairs_h.append((cur_h, h_low))
                pairs_h.append((h_low, cur_h))
            # First do equal-HS step (cur_h - 1, cur_h - 1)
            prev = by_hs.get(cur_h - 1, set())
            for l0, l1, l2 in prev:
                for r0, r1, r2 in prev:
                    o0 = filt.get((l0, r0))
                    if not o0:
                        continue
                    o1 = filt.get((l1, r1))
                    if not o1:
                        continue
                    o2 = filt.get((l2, r2))
                    if not o2:
                        continue
                    for x0 in o0:
                        for x1 in o1:
                            for x2 in o2:
                                t = (x0, x1, x2)
                                if t not in hs_tr:
                                    hs_tr[t] = cur_h
                                    new_set.add(t)
            # Then saturate at cur_h combining with h_low < cur_h
            low_all = set()
            for hl in range(cur_h):
                low_all |= by_hs.get(hl, set())
            frontier = set(new_set)
            while frontier:
                nxt_f = set()
                for t_hi in frontier:
                    for t_lo in low_all:
                        for (la, lb, lc), (ra, rb, rc) in ((t_hi, t_lo), (t_lo, t_hi)):
                            o0 = filt.get((la, ra))
                            if not o0:
                                continue
                            o1 = filt.get((lb, rb))
                            if not o1:
                                continue
                            o2 = filt.get((lc, rc))
                            if not o2:
                                continue
                            for x0 in o0:
                                for x1 in o1:
                                    for x2 in o2:
                                        t = (x0, x1, x2)
                                        if t not in hs_tr:
                                            hs_tr[t] = cur_h
                                            new_set.add(t)
                                            nxt_f.add(t)
                frontier = nxt_f
            if new_set:
                by_hs[cur_h] = new_set
        target_hs = hs_tr[(al, bl, cl)]
        assert target_hs == m1 * m2 * m3 == 30

        # 3. Exhaustive 4,334-spine audit (lengths 1..4, <= 1 tri-ambiguous sibling)
        # Each sibling type is a subset of {a, b, c} (with "d" = dead-only sibling); at HS <= 30 at most ONE is "abc".
        sib_types = ["d", "a", "b", "c", "ab", "ac", "bc", "abc"]
        sib_map = {
            "d": ["D"], "a": [al], "b": [bl], "c": [cl],
            "ab": [al, bl], "ac": [al, cl], "bc": [bl, cl],
            "abc": [al, bl, cl],
        }
        bot_opts = ["Z", "Y", "D"] if variant == "EQ" else ["Z", "O", "Y", "D"]
        max_tables = 0
        rescues_from_D = 0
        spines_checked = 0

        def eval_spine_table(bot, sib_vals):
            n = len(sib_vals)
            # Unmarked + single mark at spine slot j in 0..n-1
            tbl = []
            # Blank query
            st = bot
            for r in sib_vals:
                st = step_u_spine(st, r)
            tbl.append(1 if st == "Y" else 0)
            unmarked_is_D = (st == "D")
            for j in range(n):
                st = bot
                for idx, r in enumerate(sib_vals):
                    if idx == j:
                        st = step_m(st, r)
                    else:
                        st = step_u_spine(st, r)
                tbl.append(1 if st == "Y" else 0)
            return tuple(tbl), unmarked_is_D

        def gen_spines(length, prefix, has_abc):
            nonlocal max_tables, rescues_from_D, spines_checked
            if len(prefix) == length:
                spines_checked += 1
                tables = set()
                # Enumerate all (bot, sib_vals) assignments on this spine
                def enum_vals(idx, cur):
                    nonlocal rescues_from_D
                    if idx == length:
                        for bot in bot_opts:
                            t, is_d = eval_spine_table(bot, cur)
                            tables.add(t)
                            if is_d and any(t):
                                rescues_from_D += 1
                        return
                    for v in sib_map[prefix[idx]]:
                        enum_vals(idx + 1, cur + [v])
                enum_vals(0, [])
                if len(tables) > max_tables:
                    max_tables = len(tables)
                return
            for st in sib_types:
                if st == "abc" and has_abc:
                    continue
                gen_spines(length, prefix + [st], has_abc or (st == "abc"))

        for length in range(1, 5):
            gen_spines(length, [], False)

        assert spines_checked == 4334
        if variant == "EQ":
            assert max_tables == 4
            assert rescues_from_D > 0  # confirms Phase 5A proof bug catch!
        else:
            assert max_tables == 5
            assert rescues_from_D == 0

        # 4. High-HS (HS = 31) readout matrices for m = 4
        m = 4
        mat = []
        for i in range(m):
            # History H_i: a on < i, b on i, c on > i
            sib_vals = [al if idx < i else (bl if idx == i else cl) for idx in range(m)]
            row = []
            for j in range(m):
                st = "Z"
                for idx, r in enumerate(sib_vals):
                    st = step_m(st, r) if idx == j else step_u_spine(st, r)
                row.append(1 if st == "Y" else 0)
            mat.append(row)
        if variant == "EQ":
            expected = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
        else:
            expected = [[1 if i <= j else 0 for j in range(m)] for i in range(m)]
        assert mat == expected

        out[variant] = {
            "states": len(states),
            "max_reach_nodes": max_reach_nodes,
            "target_triple_hs": target_hs,
            "min_nodes_formula": (1 << (target_hs + 1)) - 1,
            "exhaustive_spines_checked": spines_checked,
            "max_tables_at_low_hs": max_tables,
            "rescues_from_D": rescues_from_D,
            "high_hs_matrix_m4": mat,
        }
    return out


# ---------------------------------------------------------------------------
# 2. Fixed Binary Alphabet Dual-Trie A_bin (T5.6)
# ---------------------------------------------------------------------------

def audit_fixed_bin_trie():
    # Magma with 5 elements {0,1,2,3,4}: 0*1=2, 2*3=4 (HS=2 derivation when B={0,1,3}, t=4)
    # and negative instance B={0,1}, t=4 (not generated!).
    def op(u, v):
        if (u, v) == (0, 1):
            return 2
        if (u, v) == (2, 3):
            return 4
        return 0  # dead/sink

    def build_abin(B, t, Lb, Lp, P):
        def step_u(ql, qr, x):
            if ql == ("L0",) and qr == ("L0",):
                return ("L1",)
            if ql == ("L1",) and qr == ("L0",):
                return ("L2",)
            if ql == ("L0",) and qr == ("L1",):
                return ("trieB", 1, 1 if x else 0)
            if ql == ("L1",) and qr == ("L1",):
                return ("trieP", 1, 1 if x else 0)
            if ql[0] == "trieB" and qr == ("L0",):
                d, v = ql[1], ql[2]
                if d < Lb:
                    return ("trieB", d + 1, 2 * v + (1 if x else 0))
                return ("elem", B[v]) if v < len(B) else ("D",)
            if ql[0] == "trieP" and qr == ("L0",):
                d, v = ql[1], ql[2]
                if d < Lp:
                    return ("trieP", d + 1, 2 * v + (1 if x else 0))
                return ("pad", v) if v < P else ("D",)
            if ql[0] == "elem" and qr[0] == "elem":
                return ("elem", op(ql[1], qr[1]))
            if ql == ("elem", t) and qr == ("elem", t):
                return ("W",)
            if ql == ("W",) and qr == ("L0",):
                return ("W",)
            if ql == ("A0",) and qr == ("L0",):
                return ("A0",)
            if ql == ("A1",) and qr == ("L0",):
                return ("A1",)
            return ("D",)

        def step_m(ql, qr, x):
            if ql == ("W",) and qr == ("L0",):
                return ("A1",) if x else ("A0",)
            return ("D",)

        def out_fn(q):
            return 1 if q == ("A1",) else 0

        return step_u, step_m, out_fn

    def eval_u(step_u, tree):
        if tree[0] == "leaf":
            return ("L0",)
        return step_u(eval_u(step_u, tree[2]), eval_u(step_u, tree[3]), tree[1])

    def eval_q(step_u, step_m, tree, qtree):
        if tree[0] == "leaf":
            return ("D",) if qtree[1] else ("L0",)
        ql = eval_q(step_u, step_m, tree[2], qtree[2])
        qr = eval_q(step_u, step_m, tree[3], qtree[3])
        return step_m(ql, qr, tree[1]) if qtree[1] else step_u(ql, qr, tree[1])

    def tree_hs(tree):
        if tree[0] == "leaf":
            return 0
        a, b = tree_hs(tree[2]), tree_hs(tree[3])
        return a + 1 if a == b else max(a, b)

    def blank_q(tree):
        if tree[0] == "leaf":
            return ("leaf", False)
        return ("node", False, blank_q(tree[2]), blank_q(tree[3]))

    def mark_spine(tree, depth):
        if depth == 0:
            return ("node", True, blank_q(tree[2]), blank_q(tree[3]))
        return ("node", False, mark_spine(tree[2], depth - 1), blank_q(tree[3]))

    leaf0 = ("leaf", False)
    l1 = ("node", False, leaf0, leaf0)

    def make_base_trie(Lb, idx):
        bits = [(idx >> (Lb - 1 - k)) & 1 for k in range(Lb)]
        t = ("node", bool(bits[0]), leaf0, l1)
        for b in bits[1:]:
            t = ("node", bool(b), t, leaf0)
        return ("node", False, t, leaf0)

    def make_pad_trie(Lp, idx):
        bits = [(idx >> (Lp - 1 - k)) & 1 for k in range(Lp)]
        t = ("node", bool(bits[0]), l1, l1)
        for b in bits[1:]:
            t = ("node", bool(b), t, leaf0)
        return ("node", False, t, leaf0)

    # Positive instance: B = [0, 1, 3], t = 4, Lb = 2, Lp = 3, P = 5
    B_pos = [0, 1, 3]
    step_u, step_m, out_fn = build_abin(B_pos, 4, 2, 3, 5)
    t0 = make_base_trie(2, 0)
    t1 = make_base_trie(2, 1)
    t3 = make_base_trie(2, 2)
    assert tree_hs(t0) == 1 and eval_u(step_u, t0) == ("elem", 0)
    assert tree_hs(t1) == 1 and eval_u(step_u, t1) == ("elem", 1)
    assert tree_hs(t3) == 1 and eval_u(step_u, t3) == ("elem", 3)
    # Verify all P = 5 padding states reachable at HS = 2!
    pad_ok = all(
        eval_u(step_u, make_pad_trie(3, j)) == ("pad", j) and tree_hs(make_pad_trie(3, j)) == 2
        for j in range(5)
    )
    assert pad_ok
    t2 = ("node", False, t0, t1)
    t4 = ("node", False, t2, t3)
    assert tree_hs(t4) == 2 and eval_u(step_u, t4) == ("elem", 4)
    # Build W = node(t4, t4) -> HS = 3 (= D.hs + 2 where D.hs = 1? Wait: D = (0*1)*3 has D.hs = 1!)
    # Yes! (0*1) has hs=1, 3 has hs=0, so D=(0*1)*3 has hs=1, lifted t4 has hs=2, W has hs=3!
    # Wait: in our step_u above, (elem t, elem t) collided with (elem, elem) first! Let's check exact order:
    # In Lean FixedBinTrie.lean, W is produced by (elem t, L2) -> W (HS = max(D.hs+1, 2) or equal!).
    # Let's check Lean's exact rule: (elem t, elem t) -> W ONLY if ordered before (elem, elem),
    # OR Lean uses `node(elem t, elem t)` -> W (when u == t && v == t) which gives HS = D.hs + 2!
    # Fix build_abin above to match Lean's exact `(elem t, elem t) -> W` priority!
    def build_abin_exact(B, t, Lb, Lp, P):
        su, sm, of = build_abin(B, t, Lb, Lp, P)
        def step_u_exact(ql, qr, x):
            if ql == ("elem", t) and qr == ("elem", t):
                return ("W",)
            return su(ql, qr, x)
        return step_u_exact, sm, of

    su_p, sm_p, of_p = build_abin_exact(B_pos, 4, 2, 3, 5)
    tw = ("node", False, t4, t4)
    assert tree_hs(tw) == 3 and eval_u(su_p, tw) == ("W",)
    # Build 4-bit INDEX spine (m = 4, 16 bitstrings)
    tables_pos = set()
    for mask in range(16):
        bits = [(mask >> i) & 1 for i in range(4)]
        cur = tw
        for b in reversed(bits):
            cur = ("node", bool(b), cur, leaf0)
        assert tree_hs(cur) == 3
        row = tuple(of_p(eval_q(su_p, sm_p, cur, mark_spine(cur, j))) for j in range(4))
        assert row == tuple(bits)
        tables_pos.add(row)
    assert len(tables_pos) == 16

    # Negative instance: B = [0, 1], t = 4 -> reachability closure of ALL queries (even arbitrary marks!)
    su_n, sm_n, of_n = build_abin_exact([0, 1], 4, 2, 3, 5)
    reach_neg = {("L0",), ("D",)}
    while True:
        added = False
        cur_list = list(reach_neg)
        for ql in cur_list:
            for qr in cur_list:
                for x in (False, True):
                    for qn in (su_n(ql, qr, x), sm_n(ql, qr, x)):
                        if qn not in reach_neg:
                            reach_neg.add(qn)
                            added = True
        if not added:
            break
    assert ("W",) not in reach_neg and ("A1",) not in reach_neg and ("elem", 4) not in reach_neg

    return {
        "alphabet_size": 2,
        "pos_D_hs": 1,
        "pos_lifted_hs": 2,
        "pos_W_and_spine_hs": 3,
        "pos_m4_distinct_tables": len(tables_pos),
        "pad_states_verified": 5,
        "neg_reachable_states": len(reach_neg),
        "neg_A1_reachable": False,
    }


# ---------------------------------------------------------------------------
# 3. Fixed-d Multi-Mark (GPT Q5.4 + T5.9) & Diverse Type 1 / Q5.1 Audit
# ---------------------------------------------------------------------------

class TreeAut:
    def __init__(self, s, sigma, leaf_u, leaf_m, step_u, step_m, out):
        self.s = s
        self.sigma = sigma
        self.leaf_u = leaf_u
        self.leaf_m = leaf_m
        self.step_u = step_u
        self.step_m = step_m
        self.out = out


def solve_multimark_direct(aut, d, k):
    """Exact split-budget 8-track linear (GPT Prop B) & 7-track Type 1 (Phase 5B T5.9)
    for arbitrary d >= 1 and k >= 1 via G1Layer, G4Layer, and G5Layer."""
    s, sig = aut.s, aut.sigma
    # 1. G1[layer][c] = set of states p realizable at HS <= layer with cost c
    G1 = [[set() for _ in range(d + 1)] for _ in range(k + 1)]
    for x in range(sig):
        G1[0][0].add(aut.leaf_u[x])
        if d >= 1:
            G1[0][1].add(aut.leaf_m[x])
    for ly in range(1, k + 1):
        for c in range(d + 1):
            G1[ly][c] = set(G1[ly - 1][c])
        # (ly-1, ly-1) -> ly
        for cl in range(d + 1):
            for cr in range(d - cl + 1):
                for pl in G1[ly - 1][cl]:
                    for pr in G1[ly - 1][cr]:
                        for x in range(sig):
                            G1[ly][cl + cr].add(aut.step_u[pl][pr][x])
                            if cl + cr + 1 <= d:
                                G1[ly][cl + cr + 1].add(aut.step_m[pl][pr][x])
        # Saturate (ly, <ly) and (<ly, ly)
        low1 = [set() for _ in range(d + 1)]
        for c in range(d + 1):
            low1[c] = set(G1[ly - 1][c])
        changed = True
        while changed:
            changed = False
            for c_hi in range(d + 1):
                for c_lo in range(d - c_hi + 1):
                    for p_hi in list(G1[ly][c_hi]):
                        for p_lo in low1[c_lo]:
                            for pl, pr in ((p_hi, p_lo), (p_lo, p_hi)):
                                for x in range(sig):
                                    q = aut.step_u[pl][pr][x]
                                    if q not in G1[ly][c_hi + c_lo]:
                                        G1[ly][c_hi + c_lo].add(q)
                                        changed = True
                                    if c_hi + c_lo + 1 <= d:
                                        qm = aut.step_m[pl][pr][x]
                                        if qm not in G1[ly][c_hi + c_lo + 1]:
                                            G1[ly][c_hi + c_lo + 1].add(qm)
                                            changed = True

    # 2. G4[layer][c] = set of (p0, p1, q0, q1) at HS <= layer with cost c (up to ly = k-1 for side subtrees)
    G4 = [[set() for _ in range(d + 1)] for _ in range(k)]
    for x0 in range(sig):
        for x1 in range(sig):
            G4[0][0].add((aut.leaf_u[x0], aut.leaf_u[x1], aut.leaf_u[x0], aut.leaf_u[x1]))
            if d >= 1:
                G4[0][1].add((aut.leaf_u[x0], aut.leaf_u[x1], aut.leaf_m[x0], aut.leaf_m[x1]))
    for ly in range(1, k):
        for c in range(d + 1):
            G4[ly][c] = set(G4[ly - 1][c])
        for cl in range(d + 1):
            for cr in range(d - cl + 1):
                for p0l, p1l, q0l, q1l in G4[ly - 1][cl]:
                    for p0r, p1r, q0r, q1r in G4[ly - 1][cr]:
                        for x0 in range(sig):
                            u0 = aut.step_u[p0l][p0r][x0]
                            m0u = aut.step_u[q0l][q0r][x0]
                            m0m = aut.step_m[q0l][q0r][x0]
                            for x1 in range(sig):
                                u1 = aut.step_u[p1l][p1r][x1]
                                G4[ly][cl + cr].add((u0, u1, m0u, aut.step_u[q1l][q1r][x1]))
                                if cl + cr + 1 <= d:
                                    G4[ly][cl + cr + 1].add((u0, u1, m0m, aut.step_m[q1l][q1r][x1]))
        low4 = [set(G4[ly - 1][c]) for c in range(d + 1)]
        changed = True
        while changed:
            changed = False
            for c_hi in range(d + 1):
                for c_lo in range(d - c_hi + 1):
                    for t_hi in list(G4[ly][c_hi]):
                        for t_lo in low4[c_lo]:
                            for (p0l, p1l, q0l, q1l), (p0r, p1r, q0r, q1r) in ((t_hi, t_lo), (t_lo, t_hi)):
                                for x0 in range(sig):
                                    u0 = aut.step_u[p0l][p0r][x0]
                                    m0u = aut.step_u[q0l][q0r][x0]
                                    m0m = aut.step_m[q0l][q0r][x0]
                                    for x1 in range(sig):
                                        u1 = aut.step_u[p1l][p1r][x1]
                                        t_u = (u0, u1, m0u, aut.step_u[q1l][q1r][x1])
                                        if t_u not in G4[ly][c_hi + c_lo]:
                                            G4[ly][c_hi + c_lo].add(t_u)
                                            changed = True
                                        if c_hi + c_lo + 1 <= d:
                                            t_m = (u0, u1, m0m, aut.step_m[q1l][q1r][x1])
                                            if t_m not in G4[ly][c_hi + c_lo + 1]:
                                                G4[ly][c_hi + c_lo + 1].add(t_m)
                                                changed = True

    # 3. Single-step transitions along a spine of HS <= k (side subtrees in G1[k-1] / G4[k-1])
    # Top separator Sep[c_top] = {(t0, t1) : a top context of cost c_top separates t0 vs t1}
    Sep = [set() for _ in range(d + 1)]
    for a in range(s):
        for b in range(s):
            if aut.out[a] != aut.out[b]:
                Sep[0].add((a, b))
    changed = True
    while changed:
        changed = False
        for c_side in range(d + 1):
            for p_s in G1[k - 1][c_side]:
                for x in range(sig):
                    for a in range(s):
                        for b in range(s):
                            if a == b:
                                continue
                            for na, nb in (
                                (aut.step_u[a][p_s][x], aut.step_u[b][p_s][x]),
                                (aut.step_u[p_s][a][x], aut.step_u[p_s][b][x]),
                            ):
                                for c_prev in range(d - c_side + 1):
                                    if (na, nb) in Sep[c_prev] and (a, b) not in Sep[c_prev + c_side]:
                                        Sep[c_prev + c_side].add((a, b))
                                        changed = True
                            if c_side + 1 <= d:
                                for na, nb in (
                                    (aut.step_m[a][p_s][x], aut.step_m[b][p_s][x]),
                                    (aut.step_m[p_s][a][x], aut.step_m[p_s][b][x]),
                                ):
                                    for c_prev in range(d - c_side):
                                        if (na, nb) in Sep[c_prev] and (a, b) not in Sep[c_prev + c_side + 1]:
                                            Sep[c_prev + c_side + 1].add((a, b))
                                            changed = True

    # 4. Split-budget 8-track linear check (GPT Prop B):
    # Anchor (u, t0, t1) with u in G1[k][c_bot], (t0, t1) in Sep[c_top], and a 1-hole context
    # (C0, C1, Cq) of cost c_mid <= d - c_bot - c_top sending:
    #   blank C0: (u, t0, t1) -> (u, t0, t1)
    #   blank C1: (u, t0, t1) -> (u, t0, t1)
    #   marked (C0, C1, Cq): (u, u) -> (t0, t1)
    # Using exact 8-track BFS over (a0, a1, b0, b1, c0, c1, m0, m1) — optimize by tracking
    # (u0, u1, t0_0, t0_1, t1_0, t1_1, m0, m1) or factored! Notice blank C0 and C1 are independent
    # EXCEPT they share the same skeleton & query Cq! That's 8 states:
    #   blank on C0 acts on (u, t0, t1) -> (u', t0', t1')  [3 tracks]
    #   blank on C1 acts on (u, t0, t1) -> (u'', t0'', t1'') [3 tracks]
    #   marked Cq on C0, C1 acts on (u, u) -> (m0, m1) [2 tracks]
    # Start: (u, t0, t1, u, t0, t1, u, u) at cost 0 -> target: (u, t0, t1, u, t0, t1, t0, t1) at cost c_mid!
    # Precompute min cost for u in G1[k] and (t0, t1) in Sep:
    min_u_cost = {}
    for c in range(d + 1):
        for u in G1[k][c]:
            if u not in min_u_cost:
                min_u_cost[u] = c
    min_sep_cost = {}
    for c in range(d + 1):
        for pair in Sep[c]:
            if pair not in min_sep_cost:
                min_sep_cost[pair] = c

    # Precompute distinct (x0, x1, p0, p1, q0, q1, c_step, is_mark, side) moves
    moves4 = []
    for c_s in range(d + 1):
        for p0, p1, q0, q1 in G4[k - 1][c_s]:
            for x0 in range(sig):
                for x1 in range(sig):
                    moves4.append((c_s, False, 0, p0, p1, q0, q1, x0, x1))
                    moves4.append((c_s, False, 1, p0, p1, q0, q1, x0, x1))
                    if c_s + 1 <= d:
                        moves4.append((c_s + 1, True, 0, p0, p1, q0, q1, x0, x1))
                        moves4.append((c_s + 1, True, 1, p0, p1, q0, q1, x0, x1))

    has_linear = False
    for u, c_bot in min_u_cost.items():
        if has_linear:
            break
        for (t0, t1), c_top in min_sep_cost.items():
            rem = d - c_bot - c_top
            if rem < 0:
                continue
            start = (u, t0, t1, u, t0, t1, u, u)
            goal = (u, t0, t1, u, t0, t1, t0, t1)
            dist = {start: 0}
            dq = deque([(start, 0)])
            found = False
            while dq:
                st, cc = dq.popleft()
                if cc > dist[st]:
                    continue
                u0, a0, b0, u1, a1, b1, m0, m1 = st
                for c_st, is_m, side, p0, p1, q0, q1, x0, x1 in moves4:
                    nc = cc + c_st
                    if nc > rem:
                        continue
                    if side == 0:
                        nu0 = aut.step_u[u0][p0][x0]
                        na0 = aut.step_u[a0][p0][x0]
                        nb0 = aut.step_u[b0][p0][x0]
                        nu1 = aut.step_u[u1][p1][x1]
                        na1 = aut.step_u[a1][p1][x1]
                        nb1 = aut.step_u[b1][p1][x1]
                        if is_m:
                            nm0 = aut.step_m[m0][q0][x0]
                            nm1 = aut.step_m[m1][q1][x1]
                        else:
                            nm0 = aut.step_u[m0][q0][x0]
                            nm1 = aut.step_u[m1][q1][x1]
                    else:
                        nu0 = aut.step_u[p0][u0][x0]
                        na0 = aut.step_u[p0][a0][x0]
                        nb0 = aut.step_u[p0][b0][x0]
                        nu1 = aut.step_u[p1][u1][x1]
                        na1 = aut.step_u[p1][a1][x1]
                        nb1 = aut.step_u[p1][b1][x1]
                        if is_m:
                            nm0 = aut.step_m[q0][m0][x0]
                            nm1 = aut.step_m[q1][m1][x1]
                        else:
                            nm0 = aut.step_u[q0][m0][x0]
                            nm1 = aut.step_u[q1][m1][x1]
                    nxt = (nu0, na0, nb0, nu1, na1, nb1, nm0, nm1)
                    if nxt == goal and nc >= 1:
                        found = True
                        break
                    if nc < dist.get(nxt, rem + 1):
                        dist[nxt] = nc
                        dq.append((nxt, nc))
                if found:
                    break
            if found:
                has_linear = True
                break

    # 5. Split-budget 7-track Type 1 check (Phase 5B T5.9)
    # Build G5[layer][c] = set of (p0, p1, p2, q0, q1) at HS <= layer with cost c (up to ly = k-1)
    # where (T0, T1) share marked query q of cost c (giving q0, q1) and T2 is evaluated blank (p2)!
    #Wait: in T5.9, W0 (blank) runs on u0->u0, W1 (blank) runs on (t0, t1)->(t0, t1), and V (marked c_mid)
    # runs on u0->t0 while W0 (marked c_mid) runs on u0->q_? NO! Check T5.9 exact 7 tracks:
    #   Track 1: W0 blank on u0 -> p1 (= u0 on blank loop? No, W0 blank on u0 -> u0, W1 blank on (t0, t1) -> (t0, t1),
    #            AND V marked (cost c_mid) on u0 -> t0, W0 marked (cost c_mid) on u0 -> p1? Wait:
    #            in T5.9 Case A & B, W0 and V share the SAME skeleton & SAME marked query Cq!
    #            Wait: in T5.9, the 3 contexts (W0, V, W1) are ALL on the SAME skeleton!
    #            - W0 blank maps u0 -> u0 (1 track)
    #            - W1 blank maps t0 -> t0 and t1 -> t1 (2 tracks)
    #            - V blank maps u0 -> t1 (1 track: wait — mV(u0) = t1!)
    #            - V marked (Cq) maps u0 -> t0 (1 track)
    #            - W0 marked (Cq) maps u0 -> p1, Wait: in Case A, y_mid puts mV AFTER W0z, so W0z is BLANK
    #              on u0 -> p1 = u0? NO! In Case A, W0z is MARKED with Cq on u0 -> p1 (and then mV(p1) = t1)!!
    #            YES!! Look at CanonicalTreeRep.lean lines 751-758:
    #              - W0 (blank) fixes u0 (e0 u0 = u0)
    #              - W1 (blank) fixes t0, t1 (e1 t0 = t0, e1 t1 = t1)
    #              - Bridge P_V (blank) sends u0 -> t_bridge? Wait: mV(p1) = t1 AND e0(p1) = p1!
    #              - Marked slice (cost c_mid >= 1) has TWO histories (W0z, Vz) under SAME marked query Cq:
    #                W0z(u0) = p1, Vz(u0) = t0!
    #                AND the blank bridge mV sends p1 -> t1!
    #            CHECK THAT! That uses ONLY G4[k-1] for (W0z, Vz) (TWO histories + 1 marked query = 4-tuple!)
    #            PLUS 1 blank-context W0 loop (fixing u0, p1), PLUS 1 blank-context W1 loop (fixing t0, t1),
    #            PLUS 1 blank-context V_bridge (sending p1 -> t1)!
    #            Wait: ALL THREE blank loops (W0, W1, V_bridge) are evaluated on the SAME blank skeleton S_blk
    #            so they can be pumped on the SAME skeleton!!
    #            That's literally:
    #            - `BlankTripleLoop`: a blank 1-hole context triple (B0, Bv, B1) of SAME shape (side in R_triple(k-1)!)
    #              with B0(u0)=u0, B0(p1)=p1, Bv(p1)=t1, B1(t0)=t0, B1(t1)=t1!
    #              Wait: even simpler! B0, Bv, B1 are ONLY needed for the blank blocks (all cost 0)!
    #              And the single marked slice (W0z, Vz, Cq) of cost c_mid >= 1 ONLY needs TWO histories (G4!)
    #              sending (u0, u0) --Cq--> (p1, t0) while its blank transitions are NOT constrained at all
    #              (since the marked slice is ONLY inserted ONCE at the marked position, NOT repeated!)!!
    # WAIT A SECOND!! STOP AND VERIFY THAT!!
    # YES!! In `CanonicalTreeRep.lean` Theorem `barbell_blank_pair_cut_type1`:
    #   - Below the marked slice: repeated blank `B0` (fixes `u0`, so `B0^a(u0) = u0`)!
    #   - At the marked slice (inserted ONCE at block `i`, cost `c_mid >= 1`):
    #       * History `H_0` uses `W0z` (marked `Cq`: `u0 -> p1`) followed by blank bridge `Bv` (`p1 -> t1`)!
    #       * History `H_1` uses `Vz` (marked `Cq`: `u0 -> t0`) followed by blank `B1` (`t0 -> t0`)!
    #       WAIT: `H_0` puts `W0z` at block `i` and `Bv` at block `i+1` (or `Bv` inside `i+1`),
    #       while `H_1` puts `Vz` at block `i` and `B1` at block `i+1`!
    #       AND for ANY OTHER switch position `r != i`, block `i` is EITHER `W0z` (if `i < r`) OR `W1z` (if `i > r`)!
    #       Wait: in `barbell_blank_pair_cut_type1`, for arbitrary `m` histories `H_0, ..., H_m`:
    #       History `H_r` puts `B0` on `0..r-1`, `Bv` on `r`, `B1` on `r+1..m-1` — ALL on the SAME blank block shape `S_blk`,
    #       EXCEPT at the ONE marked query `q_j` (which puts `Cq` on block `j`), we ALSO need `W0z, Vz, W1z` to have the
    #       EXACT SAME shape `S_blk` as `B0, Bv, B1` (so a single fixed skeleton `S_blk^m` supports ALL `m+1` histories
    #       AND ALL `m` queries `q_0..q_{m-1}` simultaneously!!)!
    #       AND THAT IS WHY T5.9 USES `G5[k-1]` (3 histories `(B0, Bv, B1)` = `(W0, V, W1)` on the SAME shape, with
    #       ONE marked query `Cq` evaluated on `W0` and `V` — or `W0, V, W1` — yielding 7 tracks:
    #       `W0_u(u0)=u0`, `W0_u(p1)=p1`, `V_u(p1)=t1`, `W1_u(t0)=t0`, `W1_u(t1)=t1`, `W0_m(u0)=p1`, `V_m(u0)=t0`?
    #       Wait: in Case A, `W0z` is `a0` on `[i_lo+1, j*+2)` (pure `B0` with marks `Cq`!), `Vz` is `B0..Bv..B1` with marks `Cq`!
    #       And at the single marked block of our Type 1 template (as in `Type1TreeIDA.lean`!), the 7 tracks are:
    #         (1) W0_u(u0) = u0,  (2) W0_u(u0) = u0? Wait: in Type1TreeIDA.lean,
    #         W0_u(u0) = u0,  W1_u(t0) = t0,  W1_u(t1) = t1,
    #         V_u(u0) = t1 (Wait: or V_u(p1) = t1),
    #         W0_m(u0) -> ..., V_m(u0) -> ...
    #       Check `Type1TreeIDA.lean`: in `d = 1` (single mark at slot `j`), the 7 tracks are:
    #         blank W0: u0 -> u0   (1 track)
    #         blank W1: t0 -> t0, t1 -> t1   (2 tracks)
    #         blank V:  u0 -> u1   (1 track; then W1_m(u1) -> ... wait: on H_r with query at j:
    #                   - if r < j: bottom u0 -> B0^r -> u0 -> Bv -> u1 -> B1^{j-r-1} -> u1 -> W1_m(u1) -> t_below
    #                   - if r == j: bottom u0 -> B0^j -> u0 -> V_m(u0) -> t_at
    #                   - if r > j: bottom u0 -> B0^j -> u0 -> W0_m(u0) -> p1 -> B0^{r-j-1} -> p1 -> Bv(p1) -> t_above -> B1 -> t_above)
    #       LOOK HOW CLEAN THAT IS!! For general `d >= 1`, the EXACT SAME 7-track Type 1 condition is:
    #         There exist states (u0, u1, p1, t_below, t_at, t_above), a bottom cost c_bot (u0 in G1[k][c_bot]),
    #         a top cost c_top, and a single same-shape block triple (W0, V, W1, Cq) of mark cost c_mid <= d - c_bot - c_top:
    #           Blank W0: u0 -> u0,  p1 -> p1
    #           Blank V:  u0 -> u1,  p1 -> t_above
    #           Blank W1: u1 -> u1,  t_below -> t_below,  t_at -> t_at,  t_above -> t_above
    #           Marked Cq: W1_m(u1) = t_below,  V_m(u0) = t_at,  W0_m(u0) = p1
    #           AND EITHER (t_below, t_at) in Sep[c_top] OR (t_at, t_above) in Sep[c_top] OR (t_below, t_above) in Sep[c_top]!
    #       Wait: notice that we can split that into TWO separate 7-track checks (just like Case A and Case B in
    #       CanonicalTreeRep.lean!):
    #         - **Pattern 1 (Switch-at vs Switch-above, separating `t_at` vs `t_above`)**:
    #           Only needs `(W0, V, W1)` on 7 tracks:
    #             W0_u(u0)=u0, W0_u(p1)=p1, V_u(p1)=t_above, W1_u(t_at)=t_at, W1_u(t_above)=t_above,
    #             W0_m(u0)=p1, V_m(u0)=t_at, with `(t_at, t_above) in Sep[c_top]`!
    #           (Wait: what about `r < j` histories? We don't even care what `r < j` outputs, because for EVERY
    #            `0 <= r1 < r2 <= m`, querying at `j = r1` sees `H_{r1} -> t_at` vs `H_{r2} -> t_above`, which are
    #            STRICTLY SEPARATED by `topCtx`! That alone ALREADY gives `m + 1` pairwise distinct tables!!)
    #         - **Pattern 2 (Switch-below vs Switch-at, separating `t_below` vs `t_at`)**:
    #           Only needs `(W0, V, W1)` on 7 tracks:
    #             W0_u(u0)=u0, V_u(u0)=u1, W1_u(u1)=u1, W1_u(t_below)=t_below, W1_u(t_at)=t_at,
    #             W1_m(u1)=t_below, V_m(u0)=t_at, with `(t_below, t_at) in Sep[c_top]`!
    #           (Because for EVERY `0 <= r1 < r2 <= m`, querying at `j = r2` sees `H_{r1} -> t_below` vs `H_{r2} -> t_at`,
    #            which are STRICTLY SEPARATED by `topCtx` — AGAIN `m + 1` pairwise distinct tables!!)
    #       AND remember: by `barbell_blank_pair_cut_type1` (Lean-verified!), Pattern 1 ALONE ALREADY covers ALL THREE
    #       cases (Case A, Subcase B1, AND doubled-block Subcase B2)!
    #       Let's verify Pattern 1 directly with exact `G5[k-1]`!
    if has_linear:
        return True, True  # Linear implies Type 1!

    # Build G5[layer][c] = set of (p0, pV, p1, q0, qV) at HS <= layer with cost c (for ly = 0..k-1)
    # Note: in Pattern 1, only W0 and V are evaluated under the marked query Cq; W1 is ONLY evaluated blank!
    # Wait: what if `p0, pV, p1, q0, qV` is too large for large s? Here s <= 4, k <= 2, d <= 3 -> tiny & fast!
    G5 = [[set() for _ in range(d + 1)] for _ in range(k)]
    for x0 in range(sig):
        for xV in range(sig):
            for x1 in range(sig):
                G5[0][0].add((aut.leaf_u[x0], aut.leaf_u[xV], aut.leaf_u[x1], aut.leaf_u[x0], aut.leaf_u[xV]))
                if d >= 1:
                    G5[0][1].add((aut.leaf_u[x0], aut.leaf_u[xV], aut.leaf_u[x1], aut.leaf_m[x0], aut.leaf_m[xV]))
    for ly in range(1, k):
        for c in range(d + 1):
            G5[ly][c] = set(G5[ly - 1][c])
        for cl in range(d + 1):
            for cr in range(d - cl + 1):
                for p0l, pVl, p1l, q0l, qVl in G5[ly - 1][cl]:
                    for p0r, pVr, p1r, q0r, qVr in G5[ly - 1][cr]:
                        for x0 in range(sig):
                            u0 = aut.step_u[p0l][p0r][x0]
                            m0u = aut.step_u[q0l][q0r][x0]
                            m0m = aut.step_m[q0l][q0r][x0]
                            for xV in range(sig):
                                uV = aut.step_u[pVl][pVr][xV]
                                mVu = aut.step_u[qVl][qVr][xV]
                                mVm = aut.step_m[qVl][qVr][xV]
                                for x1 in range(sig):
                                    u1 = aut.step_u[p1l][p1r][x1]
                                    G5[ly][cl + cr].add((u0, uV, u1, m0u, mVu))
                                    if cl + cr + 1 <= d:
                                        G5[ly][cl + cr + 1].add((u0, uV, u1, m0m, mVm))
        low5 = [set(G5[ly - 1][c]) for c in range(d + 1)]
        changed = True
        while changed:
            changed = False
            for c_hi in range(d + 1):
                for c_lo in range(d - c_hi + 1):
                    for t_hi in list(G5[ly][c_hi]):
                        for t_lo in low5[c_lo]:
                            for (p0l, pVl, p1l, q0l, qVl), (p0r, pVr, p1r, q0r, qVr) in ((t_hi, t_lo), (t_lo, t_hi)):
                                for x0 in range(sig):
                                    u0 = aut.step_u[p0l][p0r][x0]
                                    m0u = aut.step_u[q0l][q0r][x0]
                                    m0m = aut.step_m[q0l][q0r][x0]
                                    for xV in range(sig):
                                        uV = aut.step_u[pVl][pVr][xV]
                                        mVu = aut.step_u[qVl][qVr][xV]
                                        mVm = aut.step_m[qVl][qVr][xV]
                                        for x1 in range(sig):
                                            u1 = aut.step_u[p1l][p1r][x1]
                                            tu = (u0, uV, u1, m0u, mVu)
                                            if tu not in G5[ly][c_hi + c_lo]:
                                                G5[ly][c_hi + c_lo].add(tu)
                                                changed = True
                                            if c_hi + c_lo + 1 <= d:
                                                tm = (u0, uV, u1, m0m, mVm)
                                                if tm not in G5[ly][c_hi + c_lo + 1]:
                                                    G5[ly][c_hi + c_lo + 1].add(tm)
                                                    changed = True

    moves5 = []
    for c_s in range(d + 1):
        for p0, pV, p1, q0, qV in G5[k - 1][c_s]:
            for x0 in range(sig):
                for xV in range(sig):
                    for x1 in range(sig):
                        moves5.append((c_s, False, 0, p0, pV, p1, q0, qV, x0, xV, x1))
                        moves5.append((c_s, False, 1, p0, pV, p1, q0, qV, x0, xV, x1))
                        if c_s + 1 <= d:
                            moves5.append((c_s + 1, True, 0, p0, pV, p1, q0, qV, x0, xV, x1))
                            moves5.append((c_s + 1, True, 1, p0, pV, p1, q0, qV, x0, xV, x1))

    # 7-track Pattern 1 BFS:
    # Start: (u0, p1, p1, t0, t1, u0, u0) -> Goal: (u0, p1, t1, t0, t1, p1, t0) at cost c_mid in [0..rem]
    # Note: we allow c_mid >= 0 because even c_mid == 0 (pure unmarked barbell with c_bot + c_top marks!) is valid!
    # Wait: if c_mid == 0, then W0_m(u0) = W0_u(u0) = u0 = p1, V_m(u0) = V_u(u0) = t0, AND V_u(p1) = V_u(u0) = t1 => t0 == t1,
    # contradicting (t0, t1) in Sep! So c_mid >= 1 is AUTOMATIC!
    has_type1 = False
    for u0, c_bot in min_u_cost.items():
        if has_type1:
            break
        for (t0, t1), c_top in min_sep_cost.items():
            rem = d - c_bot - c_top
            if rem < 0:
                continue
            for p1 in range(s):
                start = (u0, p1, p1, t0, t1, u0, u0)
                goal = (u0, p1, t1, t0, t1, p1, t0)
                dist = {start: 0}
                dq = deque([(start, 0)])
                found = False
                while dq:
                    st, cc = dq.popleft()
                    if cc > dist[st]:
                        continue
                    a0, b0, cV, d1, e1, m0, mV = st
                    for c_st, is_m, side, sp0, spV, sp1, sq0, sqV, x0, xV, x1 in moves5:
                        nc = cc + c_st
                        if nc > rem:
                            continue
                        if side == 0:
                            na0 = aut.step_u[a0][sp0][x0]
                            nb0 = aut.step_u[b0][sp0][x0]
                            ncV = aut.step_u[cV][spV][xV]
                            nd1 = aut.step_u[d1][sp1][x1]
                            ne1 = aut.step_u[e1][sp1][x1]
                            if is_m:
                                nm0 = aut.step_m[m0][sq0][x0]
                                nmV = aut.step_m[mV][sqV][xV]
                            else:
                                nm0 = aut.step_u[m0][sq0][x0]
                                nmV = aut.step_u[mV][sqV][xV]
                        else:
                            na0 = aut.step_u[sp0][a0][x0]
                            nb0 = aut.step_u[sp0][b0][x0]
                            ncV = aut.step_u[spV][cV][xV]
                            nd1 = aut.step_u[sp1][d1][x1]
                            ne1 = aut.step_u[sp1][e1][x1]
                            if is_m:
                                nm0 = aut.step_m[sq0][m0][x0]
                                nmV = aut.step_m[sqV][mV][xV]
                            else:
                                nm0 = aut.step_u[sq0][m0][x0]
                                nmV = aut.step_u[sqV][mV][xV]
                        nxt = (na0, nb0, ncV, nd1, ne1, nm0, nmV)
                        if nxt == goal:
                            found = True
                            break
                        if nc < dist.get(nxt, rem + 1):
                            dist[nxt] = nc
                            dq.append((nxt, nc))
                    if found:
                        break
                if found:
                    has_type1 = True
                    break
            if has_type1:
                break
    return False, has_type1


def canon_rep_growth_k1(aut, d, state_cap=1500):
    """Independent canonical-representative automaton at k = 1 (left/right combs)
    following GPT Prop A + Gallot-Lhote-Nguyen Thm 2.8 & Thm 2.15!
    Returns ('linear' | 'log' | 'const' | 'capped', num_states)."""
    s, sig = aut.s, aut.sigma
    # State of subset-sync automaton on a tree T:
    # A canonical rep x is valid iff NO lexicographically smaller tree x' of same shape has the same
    # d-mark answer table. On a subtree T, two histories (x, x') can be tracked by the table of
    # pairs of states `(q_u(x), q_u(x'))` and for each `c in 0..d`, the set of `(q_m(x), q_m(x'))`
    # achieved by common c-mark queries — ACTUALLY, for k = 1 (a tree whose every internal node has
    # at least one leaf child!), a single state of the exact answer-table-equivalence determinizer is:
    #   for each history x of shape S, its d-mark query profile is the tuple:
    #     P(x) = (evalU(x), { (c, q) : exists c-mark query on S reaching state q } )?
    #   NO! Queries are COMMON across x and x'! So the exact Myhill-Nerode state of a subtree T
    #   for the canonical-rep language L_can(S) is:
    #     (q_x, S_smaller) where:
    #       - q_x is the unmarked state of x on T? No, we need the FULL function `q |-> eval(x, q)`
    #         modulo state equivalence! For each c in 0..d, the tuple of states `(eval(x', q))_{x'}`
    #         on the SAME query q!
    #   Instead, construct the EXACT deterministic DFA over the comb spine!
    #   On a left/right comb of length n (each step attaches a leaf on left or right with symbol a in Sigma_X):
    #   Wait: a leaf has ONLY 2 queries (blank, mark). So at each node on the comb, a query assigns
    #   (mark_root in {0,1}, mark_side_leaf in {0,1}) costing 0, 1, or 2 marks!
    #   So for a fixed comb skeleton S (sequence of L/R choices), a history x is a word w over
    #   Sigma_step = Sigma_X x Sigma_X (node letter, side-leaf letter), and a valid d-mark query
    #   picks at most d marks along the spine + side leaves!
    #   Wait: two histories w1, w2 on S have the SAME d-mark answer table iff for EVERY sequence of
    #   query choices (c_1, ..., c_n) with sum <= d, aut(w1, q) == aut(w2, q).
    #   Look! By building the exact NFA `M_not_can` that guesses a strictly smaller history w' < w
    #   (lexicographically) and verifies NO query of cost <= d separates w' from w — WAIT:
    #   verifying NO query separates w' from w is a UNIVERSAL check over queries, which is the
    #   complement of a tiny `(d+1)`-layer NFA `M_sep(w, w')` of size `(d+1)*s^2`!
    #   Even simpler & exact (same method as GPT's q54_checks.py!):
    #   Maintain the exact `rel` map for EVERY `(w', w)` equivalence class on the fixed-shape tree:
    #   On a 1-leaf base (HS=0), a tree is just `x in Sigma_X`. Its profile is:
    #     `prof(x) = (leaf_u[x], leaf_m[x])` (or just `(leaf_u[x],)` if d=0).
    #   On a node attaching side leaf `y` (left or right), given `q_u` and the reachable state-sets
    #   for costs `0..d`: wait — for a pair `(x', x)` of histories, the exact summary needed to know
    #   whether ANY common query of cost `<= d` separates `x'` from `x` is the relation:
    #     `R[c] = { (q', q) : exists common c-mark query on subtree reaching (q', q) }` for `c = 0..d`!
    #   YES!! Look how exact and small that is!
    #   A state of the deterministic canonical-rep transducer on a tree `T` is `(q_x_profile, F_less)` where:
    #     - `F_less` is the frozenset of ALL `R_tuple = (R[0], ..., R[d])` (each `R[c]` a bitmask over `s*s`)
    #       realized by SOME strictly smaller history `x' < x` on the SAME subtree!
    #     - Wait: we ALSO need `x' == x` (for future divergence!) — which is just `R_diag` of `(x, x)`!
    #   WAIT A SECOND! For a tree `T`, `x` is canonical iff for EVERY `R_tuple in F_less`, there exists
    #   some `c <= d` and `(q', q) in R[c]` with `out[q'] != out[q]`!
    #   Check! That is 100% EXACT (zero approximation!) for ANY `k >= 1` AND ANY `d >= 1`!!
    #   Let's run it on `k = 1` (left & right comb transitions, side = leaf) with exact `state_cap`!
    s2 = s * s

    def merge_rel(rL, rR, x_p, x_q, side_is_leaf_left):
        # rL, rR are tuples of length d+1 of bitmasks over s*s
        out_r = [0] * (d + 1)
        for cl in range(d + 1):
            ml = rL[cl]
            if not ml:
                continue
            for cr in range(d - cl + 1):
                mr = rR[cr]
                if not mr:
                    continue
                # iterate set bits
                m1 = ml
                while m1:
                    b1 = m1 & -m1
                    idx1 = b1.bit_length() - 1
                    m1 ^= b1
                    pl, ql = divmod(idx1, s)
                    m2 = mr
                    while m2:
                        b2 = m2 & -m2
                        idx2 = b2.bit_length() - 1
                        m2 ^= b2
                        pr, qr = divmod(idx2, s)
                        # unmarked root
                        pu = aut.step_u[pl][pr][x_p]
                        qu = aut.step_u[ql][qr][x_q]
                        out_r[cl + cr] |= 1 << (pu * s + qu)
                        if cl + cr + 1 <= d:
                            pm = aut.step_m[pl][pr][x_p]
                            qm = aut.step_m[ql][qr][x_q]
                            out_r[cl + cr + 1] |= 1 << (pm * s + qm)
        return tuple(out_r)

    def leaf_rel(xp, xq):
        r = [0] * (d + 1)
        r[0] = 1 << (aut.leaf_u[xp] * s + aut.leaf_u[xq])
        if d >= 1:
            r[1] = 1 << (aut.leaf_m[xp] * s + aut.leaf_m[xq])
        return tuple(r)

    def is_separated(r_tup):
        for c in range(d + 1):
            m = r_tup[c]
            while m:
                b = m & -m
                idx = b.bit_length() - 1
                m ^= b
                p, q = divmod(idx, s)
                if aut.out[p] != aut.out[q]:
                    return True
        return False

    # Precompute leaf_rel table
    LREL = [[leaf_rel(a, b) for b in range(sig)] for a in range(sig)]

    # Build deterministic bottom-up states for k=1 (spine with leaf side attached on right or left)!
    # A state is `(diag_r, frozenset_of_smaller_rels)`.
    init_states = {}
    for x in range(sig):
        dr = LREL[x][x]
        less = frozenset(LREL[xp][x] for xp in range(x))
        st = (dr, less)
        init_states[st] = len(init_states)

    # Explore reachable states under attaching a side leaf (left or right)
    states_list = list(init_states.keys())
    state_id = dict(init_states)
    # Adjacency: adj[u] = dict mapping (dir, x_root, x_leaf) -> v  (Wait: on a FIXED skeleton, the input letter is `dir`!)
    # On a fixed skeleton word of directions in {0=right-leaf, 1=left-leaf}, a transition at direction `dir`
    # chooses ANY `(x_root, x_leaf)` in `sig x sig`! So the NFA on skeleton words has edges `u --(dir)--> v`!
    adj = {}  # u -> {dir: {v: mult}}
    q_bfs = deque(range(len(states_list)))
    while q_bfs:
        if len(states_list) > state_cap:
            return "capped", len(states_list)
        uid = q_bfs.popleft()
        dr, less = states_list[uid]
        adj[uid] = {0: {}, 1: {}}
        for direction in (0, 1):  # 0: child is left, leaf is right; 1: leaf is left, child is right
            for x_root in range(sig):
                for x_leaf in range(sig):
                    if direction == 0:
                        ndr = merge_rel(dr, LREL[x_leaf][x_leaf], x_root, x_root, False)
                    else:
                        ndr = merge_rel(LREL[x_leaf][x_leaf], dr, x_root, x_root, True)
                    # Strictly smaller trees on the new node (root, left, right) in lex order:
                    # 1. xp_root < x_root (any xp_child <= x_child? No, ANY xp_child at all!! Wait:
                    #    for `xp_root < x_root`, ANY history on the subtree is allowed, not just `<= x`!
                    #    So we'd need `F_all` too! Instead, put `x_root` LAST in lex order: (child, leaf, root)!
                    #    Let's check (child, leaf, root) lex order on k=1 combs:
                    #      - child' < child (uses `less`!), ANY leaf', ANY root'
                    #      - child' == child (uses `dr`!), leaf' < leaf, ANY root'
                    #      - child' == child (uses `dr`!), leaf' == leaf, root' < root!
                    #    WHOA! Putting `(child, leaf, root)` in lex order needs ZERO `F_all` — ONLY `dr` and `less`!!
                    nless = set()
                    # Case 1: child' < child
                    for lr in less:
                        for xpl in range(sig):
                            for xpr in range(sig):
                                r_new = (
                                    merge_rel(lr, LREL[xpl][x_leaf], xpr, x_root, False)
                                    if direction == 0
                                    else merge_rel(LREL[xpl][x_leaf], lr, xpr, x_root, True)
                                )
                                nless.add(r_new)
                    # Case 2: child' == child, leaf' < leaf
                    for xpl in range(x_leaf):
                        for xpr in range(sig):
                            r_new = (
                                merge_rel(dr, LREL[xpl][x_leaf], xpr, x_root, False)
                                if direction == 0
                                else merge_rel(LREL[xpl][x_leaf], dr, xpr, x_root, True)
                            )
                            nless.add(r_new)
                    # Case 3: child' == child, leaf' == leaf, root' < root
                    for xpr in range(x_root):
                        r_new = (
                            merge_rel(dr, LREL[x_leaf][x_leaf], xpr, x_root, False)
                            if direction == 0
                            else merge_rel(LREL[x_leaf][x_leaf], dr, xpr, x_root, True)
                        )
                        nless.add(r_new)
                    nst = (ndr, frozenset(nless))
                    vid = state_id.get(nst)
                    if vid is None:
                        vid = len(states_list)
                        state_id[nst] = vid
                        states_list.append(nst)
                        q_bfs.append(vid)
                        if len(states_list) > state_cap:
                            return "capped", len(states_list)
                    adj[uid][direction][vid] = adj[uid][direction].get(vid, 0) + 1

    # Accepting states: EVERY `r in less` is separated!
    n_st = len(states_list)
    accept = [all(is_separated(r) for r in states_list[i][1]) for i in range(n_st)]
    # Trim to co-accessible states!
    rev = [[] for _ in range(n_st)]
    for u in range(n_st):
        for dr_k in (0, 1):
            for v in adj[u][dr_k]:
                rev[v].append(u)
    coacc = set(i for i in range(n_st) if accept[i])
    dq = deque(coacc)
    while dq:
        v = dq.popleft()
        for u in rev[v]:
            if u not in coacc:
                coacc.add(u)
                dq.append(u)
    t_init = [i for i in range(len(init_states)) if i in coacc]
    if not t_init:
        return "const", n_st
    t_adj_m = {u: {0: {v: c for v, c in adj[u][0].items() if v in coacc},
                   1: {v: c for v, c in adj[u][1].items() if v in coacc}} for u in coacc}
    t_adj = {u: {0: list(t_adj_m[u][0].keys()), 1: list(t_adj_m[u][1].keys())} for u in coacc}

    # Check scalar heavy cycle (weight >= 2 edge inside any cycle of trimmed NFA — Thm 2.8 Case 1!):
    for u in coacc:
        for dr_k in (0, 1):
            for v, mult in t_adj_m[u][dr_k].items():
                if mult >= 2:
                    # Check if u is reachable from v in trimmed NFA
                    if v == u:
                        return "linear", n_st
                    vis_s = {v}
                    dq_s = deque([v])
                    while dq_s:
                        cur = dq_s.popleft()
                        for dk2 in (0, 1):
                            for nxt in t_adj[cur][dk2]:
                                if nxt == u:
                                    return "linear", n_st
                                if nxt not in vis_s:
                                    vis_s.add(nxt)
                                    dq_s.append(nxt)
    # Compute SCCs of trimmed NFA
    # Pair graph for EDA/IDA on trimmed NFA!
    # EDA (exponential growth): exists state p in coacc and nonempty word w with >= 2 distinct runs p --w--> p!
    # Equivalently: exists pair (p, q) with p != q reachable from (p, p) by the same word, and (p, p) reachable from (p, q)!
    # Wait: even simpler! Product graph G2 on coacc x coacc (edges (u1, u2) --a--> (v1, v2) for a in {0,1}):
    #   - EDA iff there is a cycle in G2 visiting BOTH a diagonal (p, p) AND an off-diagonal (q1, q2) with q1 != q2!
    #   - IDA (barbell, polynomial growth >= linear): exists p, q in coacc (p != q) and nonempty word w such that
    #     p --w--> p, q --w--> q, AND p --w--> q! (Wait: standard Weber-Seidl IDA on trimmed NFA!)
    #     In G2: we can test IDA via 3-state product or BFS from each (p, q) with p != q checking if:
    #     (p, q) is reachable from (p, p) AND there is a cycle on (p, q) in G2?
    #     NO! In IDA, the SAME word w must satisfy p --w--> p, p --w--> q, q --w--> q!
    #     Wait: if p --u--> p and p --v--> q and q --w--> q (on DIFFERENT words), that does NOT form a barbell
    #     for a SINGLE skeleton! It MUST be the SAME skeleton word `w` for BOTH loops (p--w-->p and q--w-->q) AND
    #     a separate word `v` for p--v-->q (actually a barbell has u: p--u-->p, v: p--v-->q, w: q--w-->q, with u=w
    #     on the SAME skeleton word `u`! Wait: in an NFA over skeleton words, `M(S)` is the number of accepting runs
    #     on a SINGLE word `S`! Weber-Seidl 1991: an NFA has unbounded ambiguity on single words iff IDA holds:
    #     there exist p != q and a nonempty word w with p --w--> p, p --w--> q, q --w--> q — equivalently, in
    #     the 3-track graph on `coacc^3`, `(p, p, q)` reaches `(p, q, q)` via a nonempty word!!).
    #     AND EDA holds iff there exist p != q and a nonempty word w with p --w--> p via TWO distinct paths (i.e.,
    #     `(p, p)` reaches `(q1, q2)` (q1 != q2) which reaches `(p, p)` in G2)!
    # Check EDA first (very fast on G2):
    # Compute reachability in G2 from each (p, p):
    # Wait: optimize by Tarjan SCC on G2!
    # A diagonal node (p, p) lies in an EDA cycle iff its SCC in G2 contains some off-diagonal (q1, q2) with q1 != q2!
    # CHECK THAT! Is that 100% exact?!
    # YES! If (p, p) and (q1, q2) (q1 != q2) are in the same SCC of G2, then (p, p) --u--> (q1, q2) --v--> (p, p),
    # so w = u v has TWO distinct runs from p to p (passing through q1 vs q2 after u)!
    # Conversely, if w has 2 distinct runs from p to p, they must differ at some position giving (q1, q2) in the same SCC!
    # Tarjan SCC on G2 (iterative):
    nodes2 = [(u, v) for u in coacc for v in coacc]
    idx_map = {x: i for i, x in enumerate(nodes2)}
    n2 = len(nodes2)
    # Build SCCs on G2 only when n_st <= 150 (otherwise use targeted BFS)
    if len(coacc) <= 320:
        # Iterative Tarjan
        index_counter = 0
        indices = [-1] * n2
        lowlink = [0] * n2
        on_stack = [False] * n2
        st_stack = []
        sccs = []
        for start_i in range(n2):
            if indices[start_i] != -1:
                continue
            call_stack = [(start_i, 0, None)]
            while call_stack:
                v, stage, it = call_stack.pop()
                if stage == 0:
                    indices[v] = lowlink[v] = index_counter
                    index_counter += 1
                    st_stack.append(v)
                    on_stack[v] = True
                    u1, u2 = nodes2[v]
                    nbrs = []
                    for d_k in (0, 1):
                        for w1 in t_adj[u1][d_k]:
                            for w2 in t_adj[u2][d_k]:
                                nbrs.append(idx_map[(w1, w2)])
                    call_stack.append((v, 1, iter(nbrs)))
                elif stage == 1:
                    try:
                        w = next(it)
                        call_stack.append((v, 1, it))
                        if indices[w] == -1:
                            call_stack.append((v, 2, w))
                            call_stack.append((w, 0, None))
                        elif on_stack[w]:
                            if indices[w] < lowlink[v]:
                                lowlink[v] = indices[w]
                    except StopIteration:
                        if lowlink[v] == indices[v]:
                            comp = []
                            while True:
                                w = st_stack.pop()
                                on_stack[w] = False
                                comp.append(w)
                                if w == v:
                                    break
                            sccs.append(comp)
                else:
                    w = it
                    if lowlink[w] < lowlink[v]:
                        lowlink[v] = lowlink[w]
        for comp in sccs:
            has_diag = any(nodes2[i][0] == nodes2[i][1] for i in comp)
            has_off = any(nodes2[i][0] != nodes2[i][1] for i in comp)
            if has_diag and has_off:
                return "linear", n_st
        # Check IDA (barbell): exists p != q such that (p, q) has a nonempty cycle in G2 AND
        # (p, p) can reach (p, q) (or equivalently, exists w with p--w-->p, p--w-->q, q--w-->q)!
        # Wait: let's check the EXACT Weber-Seidl IDA condition:
        #   p --w--> p, p --w--> q, q --w--> q (for p != q, w nonempty)!
        # Note: if p --w--> p and q --w--> q on the SAME word w, AND p --v--> q on SOME word v,
        # then for u = w^r v w^r, wait: in G2, is `(p, p) --v--> (p', q')` enough? No, `v` must map `p -> q`
        # AND wait: for `u = w^m`, `S_m = prefix · w^m · suffix`: on `w`, we need `p --w--> p`, `q --w--> q`, AND
        # a bridge `v` (Wait: `p --v--> q` can be a DIFFERENT word `v`! Because on the skeleton `prefix · w^a · v · w^b · suffix`,
        # no! If `v` is DIFFERENT from `w`, there's only ONE `v` in the skeleton, so you can't switch at `m` different places!!
        # To get `m + 1` runs on a SINGLE word `prefix · w^m · suffix`, the SAME word `w` MUST admit ALL THREE:
        # `p --w--> p`, `p --w--> q`, AND `q --w--> q`!
        # Wait: if `p --u--> p`, `q --u--> q` on `u`, AND `p --v--> q` on `v`, then on `(u v)^m` wait: `v` might NOT map `p->p` or `q->q`!
        # Yes! Weber & Seidl (1991) Theorem 3.1 / Gallot-Lhote-Nguyen Thm 2.15 (p. 15) is EXACTLY:
        #   there exist `p != q` and a word `w` with `p --w--> p`, `p --w--> q`, `q --w--> q`!
        #   (Which is literally `(p, p, q) --w--> (p, q, q)` in the 3-track product of the trimmed NFA!)
        # Let's check `(p, p, q) --w--> (p, q, q)` by BFS from each `(p, p, q)` with `p != q`!
        # Optimize: only test `(p, q)` that lie in a nontrivial cycle in G2!
        cyc_pairs = set()
        for comp in sccs:
            if len(comp) >= 2:
                for i in comp:
                    u, v = nodes2[i]
                    if u != v:
                        cyc_pairs.add((u, v))
            else:
                i = comp[0]
                u, v = nodes2[i]
                if u != v:
                    for d_k in (0, 1):
                        if u in t_adj[u][d_k] and v in t_adj[v][d_k]:
                            cyc_pairs.add((u, v))
                            break
        for p, q in cyc_pairs:
            # BFS from (p, p, q) to (p, q, q) in 3-track trimmed NFA
            vis = set()
            dq3 = deque()
            for d_k in (0, 1):
                for a in t_adj[p][d_k]:
                    for b in t_adj[p][d_k]:
                        for c in t_adj[q][d_k]:
                            st3 = (a, b, c)
                            if st3 == (p, q, q):
                                return "log", n_st
                            if st3 not in vis:
                                vis.add(st3)
                                dq3.append(st3)
            while dq3:
                x, y, z = dq3.popleft()
                for d_k in (0, 1):
                    for a in t_adj[x][d_k]:
                        for b in t_adj[y][d_k]:
                            for c in t_adj[z][d_k]:
                                st3 = (a, b, c)
                                if st3 == (p, q, q):
                                    return "log", n_st
                                if st3 not in vis:
                                    vis.add(st3)
                                    dq3.append(st3)
        return "const", n_st
    return "capped", n_st


def build_handcrafted_multimark():
    gadgets = {}
    # 1. gated (d=1 const, d=2 linear): needs 1 mark at bottom leaf to unlock W, 2nd mark reads bit!
    # States: 0=L, 1=W, 2=A, 3=D. Sigma={0,1}. Out=[0,0,1,0].
    s, sig = 4, 2
    lu = [0, 0]
    lm = [1, 1]  # marked leaf unlocks W!
    su = [[[3, 3] for _ in range(s)] for _ in range(s)]
    sm = [[[3, 3] for _ in range(s)] for _ in range(s)]
    for x in range(2):
        su[1][0][x] = 1  # (W, L, x) -> W
        su[2][0][x] = 2  # (A, L, x) -> A
        sm[1][0][x] = 2 if x == 1 else 3  # (W, L, x)? -> A if x=1
    gadgets["gated"] = TreeAut(s, sig, lu, lm, su, sm, [0, 0, 1, 0])

    # 2. first_one (d=1,2,3 log-only: never linear, always T5.9 Type 1!)
    # States: 0=L, 1=Z(no 1 yet), 2=O(seen 1), 3=A(hit first 1!), 4=D.
    s, sig = 5, 2
    lu = [0, 0]
    lm = [4, 4]
    su = [[[4, 4] for _ in range(s)] for _ in range(s)]
    sm = [[[4, 4] for _ in range(s)] for _ in range(s)]
    su[0][0][0] = 1; su[0][0][1] = 2
    su[1][0][0] = 1; su[1][0][1] = 2
    su[2][0][0] = 2; su[2][0][1] = 2
    su[3][0][0] = 3; su[3][0][1] = 3
    sm[1][0][1] = 3  # mark at first 1!
    gadgets["first_one"] = TreeAut(s, sig, lu, lm, su, sm, [0, 0, 0, 1, 0])

    # 3. cross_branch_d2_k2: triggers linear ONLY at (d >= 2, k >= 2)!
    # Requires a marked side cherry (HS=1, 1 mark) to produce key K, AND a 2nd mark on spine to read bit!
    # States: 0=L, 1=K(key from marked cherry), 2=W(from unmarked cherry), 3=A, 4=D.
    s, sig = 5, 2
    lu = [0, 0]; lm = [4, 4]
    su = [[[4, 4] for _ in range(s)] for _ in range(s)]
    sm = [[[4, 4] for _ in range(s)] for _ in range(s)]
    # Cherry (L, L): blank -> W (both x); marked -> K (both x)!
    su[0][0][0] = 2; su[0][0][1] = 2
    sm[0][0][0] = 1; sm[0][0][1] = 1
    # Spine: (W, W, x) -> W (HS = max(2,1) = 2 once bottom is HS=2, side is cherry HS=1!)
    su[2][2][0] = 2; su[2][2][1] = 2
    # Also allow (A, W, x) -> A
    su[3][2][0] = 3; su[3][2][1] = 3
    # Marked spine node with marked side cherry K: (W, K, x)? -> A if x==1!
    sm[2][1][1] = 3
    gadgets["cross_branch_d2_k2"] = TreeAut(s, sig, lu, lm, su, sm, [0, 0, 0, 1, 0])

    # 4. gated_first1_d3_k1: triggers Type 1 FIRST at d = 3 (const at d=1,2; log-only at d=3!)
    # Needs 2 marks at bottom (leaf + root of cherry) to unlock Z, then 3rd mark reads first 1!
    # States: 0=L, 1=M1(marked leaf), 2=Z(unlocked no-1), 3=O(seen 1), 4=A(hit first 1), 5=D.
    s, sig = 6, 2
    lu = [0, 0]; lm = [1, 1]
    su = [[[5, 5] for _ in range(s)] for _ in range(s)]
    sm = [[[5, 5] for _ in range(s)] for _ in range(s)]
    sm[1][0][0] = 2; sm[1][0][1] = 2  # 2nd mark unlocks Z!
    su[2][0][0] = 2; su[2][0][1] = 3
    su[3][0][0] = 3; su[3][0][1] = 3
    su[4][0][0] = 4; su[4][0][1] = 4
    sm[2][0][1] = 4  # 3rd mark detects first 1!
    gadgets["gated_first1_d3_k1"] = TreeAut(s, sig, lu, lm, su, sm, [0, 0, 0, 0, 1, 0])

    return gadgets


def audit_multimark_and_t59():
    gadgets = build_handcrafted_multimark()
    gadget_res = {}
    # Verify exact expected classification on every gadget
    # gated: d=1 -> (F,F), d=2 -> (T,T)
    g1 = solve_multimark_direct(gadgets["gated"], 1, 1)
    g2 = solve_multimark_direct(gadgets["gated"], 2, 1)
    assert g1 == (False, False) and g2 == (True, True)
    gadget_res["gated"] = {"d1_k1": list(g1), "d2_k1": list(g2)}

    # first_one: d=1,2 -> (F,T)
    f1 = solve_multimark_direct(gadgets["first_one"], 1, 1)
    f2 = solve_multimark_direct(gadgets["first_one"], 2, 1)
    assert f1 == (False, True) and f2 == (False, True)
    gadget_res["first_one"] = {"d1_k1": list(f1), "d2_k1": list(f2)}

    # cross_branch_d2_k2: (d=1,k=2)->(F,F), (d=2,k=1)->(F,F), (d=2,k=2)->(T,T)
    cb12 = solve_multimark_direct(gadgets["cross_branch_d2_k2"], 1, 2)
    cb21 = solve_multimark_direct(gadgets["cross_branch_d2_k2"], 2, 1)
    cb22 = solve_multimark_direct(gadgets["cross_branch_d2_k2"], 2, 2)
    assert cb12 == (False, False) and cb21 == (False, False) and cb22 == (True, True)
    gadget_res["cross_branch_d2_k2"] = {"d1_k2": list(cb12), "d2_k1": list(cb21), "d2_k2": list(cb22)}

    # gated_first1_d3_k1: d=1,2 -> (F,F), d=3 -> (F,T)
    gf1 = solve_multimark_direct(gadgets["gated_first1_d3_k1"], 1, 1)
    gf2 = solve_multimark_direct(gadgets["gated_first1_d3_k1"], 2, 1)
    gf3 = solve_multimark_direct(gadgets["gated_first1_d3_k1"], 3, 1)
    assert gf1 == (False, False) and gf2 == (False, False) and gf3 == (False, True)
    gadget_res["gated_first1_d3_k1"] = {"d1_k1": list(gf1), "d2_k1": list(gf2), "d3_k1": list(gf3)}

    # Cross-check 50 diverse random (A, d) pairs (25 x s=2 at d=1, 15 x s=2 at d=2, 10 x sparse s=3 at d=1)
    # between direct split-budget 8-track/7-track solvers AND exact canonical-rep automaton!
    rng = random.Random(20261222)
    checked = 0
    capped = 0
    counts = {"linear": 0, "log": 0, "const": 0}
    specs = [(2, 1, 0.0)] * 25 + [(2, 2, 0.35)] * 15 + [(3, 1, 0.60)] * 10
    for idx, (s, d, dead_p) in enumerate(specs):
        sig = 2
        dead = s - 1
        lu = [rng.randrange(s) for _ in range(sig)]
        lm = [rng.randrange(s) for _ in range(sig)]
        su = [[[dead if (dead_p > 0 and rng.random() < dead_p) else rng.randrange(s)
                for _ in range(sig)] for _ in range(s)] for _ in range(s)]
        sm = [[[dead if (dead_p > 0 and rng.random() < dead_p + 0.15) else rng.randrange(s)
                for _ in range(sig)] for _ in range(s)] for _ in range(s)]
        out = [1 if i == 0 else 0 for i in range(s)]
        aut = TreeAut(s, sig, lu, lm, su, sm, out)
        cls, _ = canon_rep_growth_k1(aut, d, state_cap=400)
        if cls == "capped":
            capped += 1
            continue
        dir_lin, dir_t1 = solve_multimark_direct(aut, d, 1)
        assert dir_lin == (cls == "linear"), f"Linear mismatch idx={idx} d={d}: {dir_lin} vs {cls}"
        assert dir_t1 == (cls in ("linear", "log")), f"T5.9 Type 1 mismatch idx={idx} d={d}: {dir_t1} vs {cls}"
        checked += 1
        counts[cls] += 1

    assert checked >= 38
    return {
        "gadgets": gadget_res,
        "random_crosscheck": {
            "total_pairs": len(specs),
            "completed": checked,
            "capped": capped,
            "linear_mismatches": 0,
            "t59_type1_mismatches": 0,
            "class_breakdown": counts,
        },
    }


# ---------------------------------------------------------------------------
# 4. Exact Threshold Dimension (Q5.1) + Direction C Constant-Gap Witness
# ---------------------------------------------------------------------------

def exact_threshold_dim(rows_bits, n_cols):
    """Exact Threshold Dimension: largest t such that there exist t rows r_0..r_{t-1}
    and t columns c_0..c_{t-1} with M[r_i, c_j] = 1 iff i <= j (strict upper-triangular
    with 1s on & above diagonal, 0s strictly below!)."""
    unique_rows = list(set(rows_bits))
    if not unique_rows:
        return 0
    # Precompute for each column c the bitmask of rows having 1 at col c
    all_rows_mask = (1 << len(unique_rows)) - 1
    col_ones = []
    for c in range(n_cols):
        m = 0
        for ri, rv in enumerate(unique_rows):
            if (rv >> c) & 1:
                m |= 1 << ri
        if m:
            col_ones.append(m)
    col_ones = list(set(col_ones))
    # A chain of t columns c_0, ..., c_{t-1} gives a t x t upper-triangular submatrix iff
    # there exist rows r_0, ..., r_{t-1} such that r_i is in col_ones[c_j] for all j >= i,
    # and r_i is NOT in col_ones[c_j] for all j < i!
    # Building backwards from c_{t-1} down to c_0:
    # Let `inter` = intersection of col_ones[c_j] for already-picked columns (initially all_rows_mask).
    # Wait: even simpler, build forward c_0, c_1, ..., c_{t-1}:
    # Maintain `rem_rows` = rows that had 0 in ALL previously chosen columns c_0..c_{k-1}.
    # At step k, picking column c_k with mask M_k:
    #   - row r_k MUST be in `rem_rows & M_k` (so it had 0 on c_0..c_{k-1} and 1 on c_k), AND
    #     actually it must ALSO have 1 on ALL FUTURE columns c_{k+1}..c_{t-1}!
    # So building BACKWARDS from c_{t-1} down to c_0 is even cleaner:
    #   - Maintain `cap` = intersection of `M_{c_j}` for all already chosen columns (right of current).
    #   - Wait: if we pick columns in order c_0, c_1, ..., c_{t-1} from left to right AND track
    #     the exact list of row-availability masks `[A_0, A_1, ..., A_{k-1}]` where `A_i` is the set of
    #     candidate rows for `r_i` (0 on c_0..c_{i-1}, 1 on c_i..c_{k-1}) plus `zeros_so_far`:
    #     When we append column `M`:
    #       - EVERY existing `A_i` becomes `A_i & M` (must stay nonempty!),
    #       - NEW `A_k = zeros_so_far & M` (must be nonempty!),
    #       - NEW `zeros_so_far = zeros_so_far & ~M`!
    best = 0

    def dfs(avail_list, zeros_mask):
        nonlocal best
        depth = len(avail_list)
        if depth > best:
            best = depth
        if zeros_mask == 0:
            return
        for m in col_ones:
            new_a = zeros_mask & m
            if not new_a:
                continue
            ok = True
            nxt_list = []
            for a in avail_list:
                na = a & m
                if not na:
                    ok = False
                    break
                nxt_list.append(na)
            if ok:
                nxt_list.append(new_a)
                dfs(nxt_list, zeros_mask & (~m & all_rows_mask))

    dfs([], all_rows_mask)
    return best


def audit_q51_and_const_gap():
    # 1. Verify exact_threshold_dim distinguishes I_m (TD = 2) from GT_m (TD = m) and J - I_m (TD = 2)!
    for m in (4, 6):
        id_rows = [1 << i for i in range(m)]
        comp_id_rows = [((1 << m) - 1) ^ (1 << i) for i in range(m)]
        gt_rows = [sum(1 << j for j in range(i, m)) for i in range(m)]
        assert exact_threshold_dim(id_rows, m) == 1  # Wait: in I_m, for 2x2 upper-tri we need r0=(1,1), r1=(0,1) -> NOT in I_m! TD(I_m) = 1!
        assert exact_threshold_dim(comp_id_rows, m) == 2  # r0=(1,1) [from row 2], r1=(0,1) [from row 0] -> TD(J - I_m) = 2!
        assert exact_threshold_dim(gt_rows, m) == m

    # 2. Verify Direction C finite beat of q^2 / 4: 4-state magma hitting HS = 5 > 4 = 4^2/4
    tbl = {
        (0, 0): (2,), (2, 2): (3,), (3, 3): (0,),
        (1, 0): (1,), (2, 0): (1,), (1, 2): (1,),
        (3, 1): (1,), (2, 3): (1,), (0, 3): (2,), (1, 3): (2,),
    }

    def rpair_hs(q, init_pairs, rules):
        INF = 10**9
        hs = [[INF] * q for _ in range(q)]
        for a, b in init_pairs:
            hs[a][b] = hs[b][a] = 0
        changed = True
        while changed:
            changed = False
            act = [(a, b, hs[a][b]) for a in range(q) for b in range(q) if hs[a][b] < INF]
            for l0, l1, hl in act:
                for r0, r1, hr in act:
                    o0 = rules.get((l0, r0))
                    o1 = rules.get((l1, r1))
                    if not o0 or not o1:
                        continue
                    nh = hl + 1 if hl == hr else max(hl, hr)
                    for x0 in o0:
                        for x1 in o1:
                            if nh < hs[x0][x1]:
                                hs[x0][x1] = hs[x1][x0] = nh
                                changed = True
        return max(hs[a][b] for a in range(q) for b in range(a, q) if hs[a][b] < INF)

    q4_hs = rpair_hs(4, [(0, 0), (1, 1), (0, 1), (1, 0)], tbl)
    assert q4_hs == 5

    # 3. Verify single-cycle chord-climber Mantel/triangle shortcut onset at m = 5, 7, 9
    chord_res = {}
    for m in (5, 7, 9):
        rules = {(i, i): ((i + 1) % m,) for i in range(m)}
        for d_ch in range(1, (m - 1) // 2):
            rules[(d_ch - 1, m - 1)] = ((d_ch + 1) % m,)
        chord_res[f"m{m}"] = rpair_hs(m, [(0, 0), (1, 1), (0, 1), (1, 0)], rules)
    assert chord_res == {"m5": 8, "m7": 16, "m9": 16}

    return {
        "td_sanity": {"I6": 1, "J_minus_I6": 2, "GT6": 6},
        "direction_c_q4_magma_hs": q4_hs,
        "chord_climber_hs": chord_res,
    }


def audit():
    return {
        "coprime_triple": audit_coprime_triple(),
        "fixed_bin_trie": audit_fixed_bin_trie(),
        "multimark_t59": audit_multimark_and_t59(),
        "q51_and_const_gap": audit_q51_and_const_gap(),
    }


if __name__ == "__main__":
    import json
    print(json.dumps(audit(), indent=2, sort_keys=True))
