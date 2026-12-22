/-
  MultiMarkTemplate.lean
  ======================
  Lean 4.19.0 + Std-only formalization of the Phase 5B multi-mark (fixed-d and
  binary-d) layered side-table characterization, split-budget 8-track INDEX
  sufficiency, and BOTH the O(s^2 + d) and budget-independent O(s^4) Horton-Strahler
  truncation theorems for G4 witnesses.

  Core theorems verified (all axiom-clean, zero `sorry`):
    1. `hs_le_unmarked_plus_marks`        -- If all unmarked subtrees have HS <= H0, then HS(T) <= H0 + marks(q).
    2. `g1Layer_iff_realizable`           -- Exact soundness & completeness of 1-track table G1Layer(k, c).
    3. `g4Layer_iff_realizable`           -- Exact soundness & completeness of 4-track table G4Layer(k, c).
    4. `multimark_split_index_sufficient` -- Any split-budget 8-track template of HS <= k and total cost <= d
                                             generates 2^m pairwise distinct d-mark answer tables on a single
                                             skeleton of HS <= k and linear size O(m).
    5. `g4_exists_bounded_hs_witness`     -- Every realizable G4 tuple at cost c (for s >= 1 states) has a
                                             witness with cost c' <= c and
                                             HS <= min(s*(s+1)/2 - 1 + c, s*(s+1)/2 + s^2*(s^2+1)/2 - 1).
-/

import Std

namespace MultiMarkTemplate

/-! ## Part 0: Shapes, full binary trees, marks, and Horton-Strahler bounds -/

inductive Shape : Type where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq, Repr

inductive Tree (α : Type) : Type where
  | leaf : α → Tree α
  | node : α → Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def Shape.size : Shape → Nat
  | .leaf => 1
  | .node l r => 1 + l.size + r.size

def Shape.height : Shape → Nat
  | .leaf => 0
  | .node l r => 1 + max l.height r.height

def hsStep (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

def Shape.hs : Shape → Nat
  | .leaf => 0
  | .node l r => hsStep l.hs r.hs

def marks : Tree Bool → Nat
  | .leaf b => if b then 1 else 0
  | .node b l r => (if b then 1 else 0) + marks l + marks r

def blankQuery : Shape → Tree Bool
  | .leaf => .leaf false
  | .node l r => .node false (blankQuery l) (blankQuery r)

theorem blankQuery_shape (S : Shape) : (blankQuery S).shape = S := by
  induction S with
  | leaf => rfl
  | node l r ihl ihr => simp [blankQuery, Tree.shape, ihl, ihr]

theorem blankQuery_marks (S : Shape) : marks (blankQuery S) = 0 := by
  induction S with
  | leaf => rfl
  | node l r ihl ihr => simp [blankQuery, marks, ihl, ihr]

theorem shape_size_pos (S : Shape) : 1 ≤ S.size := by
  cases S with
  | leaf => exact Nat.le_refl 1
  | node l r => simp only [Shape.size]; omega

theorem hsStep_mono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    hsStep a₁ b₁ ≤ hsStep a₂ b₂ := by
  unfold hsStep
  split <;> split <;> omega

theorem hsStep_le_of_le_pred {k a b : Nat} (hk : 1 ≤ k) (ha : a ≤ k) (hb : b ≤ k - 1) :
    hsStep a b ≤ k := by
  unfold hsStep; split <;> omega

theorem hsStep_le_of_pred_le {k a b : Nat} (hk : 1 ≤ k) (ha : a ≤ k - 1) (hb : b ≤ k) :
    hsStep a b ≤ k := by
  unfold hsStep; split <;> omega

theorem hs_le_height (S : Shape) : S.hs ≤ S.height := by
  induction S with
  | leaf => simp [Shape.hs, Shape.height]
  | node l r ihl ihr =>
    simp only [Shape.hs, Shape.height, hsStep]
    split <;> omega

-- Key structural lemma: if every unmarked subtree of a query tree q has HS <= H0,
-- then the entire tree has HS <= H0 + marks q!
def AllUnmarkedHSLe (H0 : Nat) : Tree Bool → Prop
  | .leaf b => (b = false → 0 ≤ H0)
  | .node b l r =>
    (marks (.node b l r) = 0 → (Tree.node b l r).shape.hs ≤ H0) ∧
    AllUnmarkedHSLe H0 l ∧ AllUnmarkedHSLe H0 r

theorem hs_le_unmarked_plus_marks (H0 : Nat) (q : Tree Bool)
    (hu : AllUnmarkedHSLe H0 q) :
    q.shape.hs ≤ H0 + marks q := by
  induction q with
  | leaf b =>
    simp only [Tree.shape, Shape.hs]; omega
  | node b l r ihl ihr =>
    obtain ⟨hroot, hul, hur⟩ := hu
    by_cases hm0 : marks (.node b l r) = 0
    · have h := hroot hm0; omega
    · have hml := ihl hul
      have hmr := ihr hur
      simp only [Tree.shape, Shape.hs]
      simp only [marks] at hm0 ⊢
      by_cases hl0 : marks l = 0
      · by_cases hr0 : marks r = 0
        · -- Both children unmarked, so root is marked (`b = true`), marks >= 1!
          have hb : (if b then 1 else 0) = 1 := by cases b <;> simp_all
          have hls : l.shape.hs ≤ H0 := by omega
          have hrs : r.shape.hs ≤ H0 := by omega
          unfold hsStep; split <;> omega
        · -- Left unmarked (hs <= H0), right has marks r >= 1 (hs <= H0 + marks r)!
          have hls : l.shape.hs ≤ H0 := by omega
          unfold hsStep; split <;> omega
      · by_cases hr0 : marks r = 0
        · -- Left has marks l >= 1, right unmarked (hs <= H0)!
          have hrs : r.shape.hs ≤ H0 := by omega
          unfold hsStep; split <;> omega
        · -- Both children have >= 1 mark => max(ml, mr) + 1 <= ml + mr!
          unfold hsStep; split <;> omega

/-! ## Part 1: Multi-mark tree automaton & exactness of G1Layer and G4Layer -/

structure MMAut (Q Sym Out : Type) where
  leafU : Sym → Q
  leafM : Sym → Q
  stepU : Q → Q → Sym → Q
  stepM : Q → Q → Sym → Q
  out : Q → Out

def evalU {Q Sym Out : Type} (A : MMAut Q Sym Out) : Tree Sym → Q
  | .leaf x => A.leafU x
  | .node x l r => A.stepU (evalU A l) (evalU A r) x

def evalQ {Q Sym Out : Type} (A : MMAut Q Sym Out) : Tree Sym → Tree Bool → Q
  | .leaf x, .leaf b => if b then A.leafM x else A.leafU x
  | .node x l r, .node b lq rq =>
    if b then A.stepM (evalQ A l lq) (evalQ A r rq) x
    else A.stepU (evalQ A l lq) (evalQ A r rq) x
  | .leaf x, _ => A.leafU x
  | .node x l r, _ => A.stepU (evalU A l) (evalU A r) x

theorem evalQ_eq_evalU_of_marks_zero {Q Sym Out : Type} (A : MMAut Q Sym Out)
    (T : Tree Sym) (q : Tree Bool) (hsh : T.shape = q.shape) (hm : marks q = 0) :
    evalQ A T q = evalU A T := by
  induction T generalizing q with
  | leaf x =>
    cases q with
    | node _ _ _ => simp [Tree.shape] at hsh
    | leaf b =>
      cases b
      · rfl
      · simp [marks] at hm
  | node x l r ihl ihr =>
    cases q with
    | leaf _ => simp [Tree.shape] at hsh
    | node b lq rq =>
      simp only [Tree.shape, Shape.node.injEq] at hsh
      cases b
      · simp only [marks] at hm
        have hml : marks lq = 0 := by omega
        have hmr : marks rq = 0 := by omega
        simp [evalQ, evalU, ihl lq hsh.1 hml, ihr rq hsh.2 hmr]
      · simp [marks] at hm

theorem evalQ_blankQuery {Q Sym Out : Type} (A : MMAut Q Sym Out) (T : Tree Sym) :
    evalQ A T (blankQuery T.shape) = evalU A T :=
  evalQ_eq_evalU_of_marks_zero A T (blankQuery T.shape)
    (blankQuery_shape T.shape).symm (blankQuery_marks T.shape)

-- Exact 1-track layered relation `G1Layer A k c p`:
-- State `p` is realizable by a tree of HS <= k and a query of exactly `c` marks.
inductive G1Layer {Q Sym Out : Type} (A : MMAut Q Sym Out) : Nat → Nat → Q → Prop where
  | leafU (k : Nat) (x : Sym) : G1Layer A k 0 (A.leafU x)
  | leafM (k : Nat) (x : Sym) : G1Layer A k 1 (A.leafM x)
  | nodeU {k kl kr cl cr : Nat} {pl pr : Q} (x : Sym) :
      hsStep kl kr ≤ k →
      G1Layer A kl cl pl → G1Layer A kr cr pr →
      G1Layer A k (cl + cr) (A.stepU pl pr x)
  | nodeM {k kl kr cl cr : Nat} {pl pr : Q} (x : Sym) :
      hsStep kl kr ≤ k →
      G1Layer A kl cl pl → G1Layer A kr cr pr →
      G1Layer A k (1 + cl + cr) (A.stepM pl pr x)

theorem g1Layer_mono {Q Sym Out : Type} {A : MMAut Q Sym Out} {k₁ k₂ c : Nat} {p : Q}
    (hle : k₁ ≤ k₂) (h : G1Layer A k₁ c p) : G1Layer A k₂ c p := by
  cases h with
  | leafU _ x => exact .leafU k₂ x
  | leafM _ x => exact .leafM k₂ x
  | nodeU x hhs hl hr => exact .nodeU x (Nat.le_trans hhs hle) hl hr
  | nodeM x hhs hl hr => exact .nodeM x (Nat.le_trans hhs hle) hl hr

theorem g1Layer_iff_realizable {Q Sym Out : Type} (A : MMAut Q Sym Out) (k c : Nat) (p : Q) :
    G1Layer A k c p ↔
      ∃ (T : Tree Sym) (q : Tree Bool),
        T.shape = q.shape ∧ T.shape.hs ≤ k ∧ marks q = c ∧ evalQ A T q = p := by
  constructor
  · intro h
    induction h with
    | leafU k x =>
      exact ⟨.leaf x, .leaf false, rfl, Nat.zero_le k, rfl, rfl⟩
    | leafM k x =>
      exact ⟨.leaf x, .leaf true, rfl, Nat.zero_le k, rfl, rfl⟩
    | nodeU x hhs _ _ ihl ihr =>
      obtain ⟨Tl, ql, hshL, hhsL, hmL, heL⟩ := ihl
      obtain ⟨Tr, qr, hshR, hhsR, hmR, heR⟩ := ihr
      refine ⟨.node x Tl Tr, .node false ql qr, ?_, ?_, ?_, ?_⟩
      · simp [Tree.shape, hshL, hshR]
      · simp only [Tree.shape, Shape.hs]
        exact Nat.le_trans (hsStep_mono hhsL hhsR) hhs
      · simp [marks, hmL, hmR]
      · simp [evalQ, heL, heR]
    | nodeM x hhs _ _ ihl ihr =>
      obtain ⟨Tl, ql, hshL, hhsL, hmL, heL⟩ := ihl
      obtain ⟨Tr, qr, hshR, hhsR, hmR, heR⟩ := ihr
      refine ⟨.node x Tl Tr, .node true ql qr, ?_, ?_, ?_, ?_⟩
      · simp [Tree.shape, hshL, hshR]
      · simp only [Tree.shape, Shape.hs]
        exact Nat.le_trans (hsStep_mono hhsL hhsR) hhs
      · simp [marks, hmL, hmR]
      · simp [evalQ, heL, heR]
  · rintro ⟨T, q, hsh, hhs, hm, he⟩
    induction T generalizing k c p q with
    | leaf x =>
      cases q with
      | node _ _ _ => simp [Tree.shape] at hsh
      | leaf b =>
        cases b <;> simp only [marks, evalQ] at hm he <;> subst hm he
        · exact .leafU k x
        · exact .leafM k x
    | node x l r ihl ihr =>
      cases q with
      | leaf _ => simp [Tree.shape] at hsh
      | node b lq rq =>
        simp only [Tree.shape, Shape.node.injEq] at hsh
        simp only [Tree.shape, Shape.hs] at hhs
        have gl := ihl l.shape.hs (marks lq) (evalQ A l lq) lq hsh.1 (Nat.le_refl _) rfl rfl
        have gr := ihr r.shape.hs (marks rq) (evalQ A r rq) rq hsh.2 (Nat.le_refl _) rfl rfl
        cases b
        · simp only [marks, evalQ, Bool.false_eq_true, ite_false] at hm he
          have hc : c = marks lq + marks rq := by omega
          subst hc he
          exact .nodeU x hhs gl gr
        · simp only [marks, evalQ, ite_true] at hm he
          have hc : c = 1 + marks lq + marks rq := by omega
          subst hc he
          exact .nodeM x hhs gl gr

-- Exact 4-track layered side-table relation `G4Layer A k c p0 p1 q0 q1`:
-- Two same-shape histories (T0, T1) of HS <= k and one common query q of cost `c`
-- realizing (evalU T0 = p0, evalU T1 = p1, evalQ T0 q = q0, evalQ T1 q = q1).
inductive G4Layer {Q Sym Out : Type} (A : MMAut Q Sym Out) : Nat → Nat → Q → Q → Q → Q → Prop where
  | leafU (k : Nat) (x0 x1 : Sym) :
      G4Layer A k 0 (A.leafU x0) (A.leafU x1) (A.leafU x0) (A.leafU x1)
  | leafM (k : Nat) (x0 x1 : Sym) :
      G4Layer A k 1 (A.leafU x0) (A.leafU x1) (A.leafM x0) (A.leafM x1)
  | nodeU {k kl kr cl cr : Nat} {p0l p1l q0l q1l p0r p1r q0r q1r : Q} (x0 x1 : Sym) :
      hsStep kl kr ≤ k →
      G4Layer A kl cl p0l p1l q0l q1l →
      G4Layer A kr cr p0r p1r q0r q1r →
      G4Layer A k (cl + cr)
        (A.stepU p0l p0r x0) (A.stepU p1l p1r x1)
        (A.stepU q0l q0r x0) (A.stepU q1l q1r x1)
  | nodeM {k kl kr cl cr : Nat} {p0l p1l q0l q1l p0r p1r q0r q1r : Q} (x0 x1 : Sym) :
      hsStep kl kr ≤ k →
      G4Layer A kl cl p0l p1l q0l q1l →
      G4Layer A kr cr p0r p1r q0r q1r →
      G4Layer A k (1 + cl + cr)
        (A.stepU p0l p0r x0) (A.stepU p1l p1r x1)
        (A.stepM q0l q0r x0) (A.stepM q1l q1r x1)

theorem g4Layer_iff_realizable {Q Sym Out : Type} (A : MMAut Q Sym Out)
    (k c : Nat) (p0 p1 q0 q1 : Q) :
    G4Layer A k c p0 p1 q0 q1 ↔
      ∃ (T0 T1 : Tree Sym) (q : Tree Bool),
        T0.shape = q.shape ∧ T1.shape = q.shape ∧ T0.shape.hs ≤ k ∧ marks q = c ∧
        evalU A T0 = p0 ∧ evalU A T1 = p1 ∧ evalQ A T0 q = q0 ∧ evalQ A T1 q = q1 := by
  constructor
  · intro h
    induction h with
    | leafU k x0 x1 =>
      exact ⟨.leaf x0, .leaf x1, .leaf false, rfl, rfl, Nat.zero_le k, rfl, rfl, rfl, rfl, rfl⟩
    | leafM k x0 x1 =>
      exact ⟨.leaf x0, .leaf x1, .leaf true, rfl, rfl, Nat.zero_le k, rfl, rfl, rfl, rfl, rfl⟩
    | nodeU x0 x1 hhs _ _ ihl ihr =>
      obtain ⟨T0l, T1l, ql, h0l, h1l, hhsL, hmL, hp0l, hp1l, hq0l, hq1l⟩ := ihl
      obtain ⟨T0r, T1r, qr, h0r, h1r, hhsR, hmR, hp0r, hp1r, hq0r, hq1r⟩ := ihr
      refine ⟨.node x0 T0l T0r, .node x1 T1l T1r, .node false ql qr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Tree.shape, h0l, h0r]
      · simp [Tree.shape, h1l, h1r]
      · simp only [Tree.shape, Shape.hs]; exact Nat.le_trans (hsStep_mono hhsL hhsR) hhs
      · simp [marks, hmL, hmR]
      · simp [evalU, hp0l, hp0r]
      · simp [evalU, hp1l, hp1r]
      · simp [evalQ, hq0l, hq0r]
      · simp [evalQ, hq1l, hq1r]
    | nodeM x0 x1 hhs _ _ ihl ihr =>
      obtain ⟨T0l, T1l, ql, h0l, h1l, hhsL, hmL, hp0l, hp1l, hq0l, hq1l⟩ := ihl
      obtain ⟨T0r, T1r, qr, h0r, h1r, hhsR, hmR, hp0r, hp1r, hq0r, hq1r⟩ := ihr
      refine ⟨.node x0 T0l T0r, .node x1 T1l T1r, .node true ql qr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Tree.shape, h0l, h0r]
      · simp [Tree.shape, h1l, h1r]
      · simp only [Tree.shape, Shape.hs]; exact Nat.le_trans (hsStep_mono hhsL hhsR) hhs
      · simp [marks, hmL, hmR]
      · simp [evalU, hp0l, hp0r]
      · simp [evalU, hp1l, hp1r]
      · simp [evalQ, hq0l, hq0r]
      · simp [evalQ, hq1l, hq1r]
  · rintro ⟨T0, T1, q, h0, h1, hhs, hm, hp0, hp1, hq0, hq1⟩
    induction q generalizing k c p0 p1 q0 q1 T0 T1 with
    | leaf b =>
      cases T0 with
      | node _ _ _ => simp [Tree.shape] at h0
      | leaf x0 =>
        cases T1 with
        | node _ _ _ => simp [Tree.shape] at h1
        | leaf x1 =>
          cases b <;> simp only [marks, evalU, evalQ] at hm hp0 hp1 hq0 hq1 <;>
            subst hm hp0 hp1 hq0 hq1
          · exact .leafU k x0 x1
          · exact .leafM k x0 x1
    | node b lq rq ihl ihr =>
      cases T0 with
      | leaf _ => simp [Tree.shape] at h0
      | node x0 T0l T0r =>
        cases T1 with
        | leaf _ => simp [Tree.shape] at h1
        | node x1 T1l T1r =>
          simp only [Tree.shape, Shape.node.injEq] at h0 h1
          simp only [Tree.shape, Shape.hs] at hhs
          have gl := ihl T0l.shape.hs (marks lq)
            (evalU A T0l) (evalU A T1l) (evalQ A T0l lq) (evalQ A T1l lq) T0l T1l
            h0.1 h1.1 (Nat.le_refl _) rfl rfl rfl rfl rfl
          have gr := ihr T0r.shape.hs (marks rq)
            (evalU A T0r) (evalU A T1r) (evalQ A T0r rq) (evalQ A T1r rq) T0r T1r
            h0.2 h1.2 (Nat.le_refl _) rfl rfl rfl rfl rfl
          cases b
          · simp only [marks, evalU, evalQ, Bool.false_eq_true, ite_false] at hm hp0 hp1 hq0 hq1
            have hc : c = marks lq + marks rq := by omega
            subst hc hp0 hp1 hq0 hq1
            exact .nodeU x0 x1 hhs gl gr
          · simp only [marks, evalU, evalQ, ite_true] at hm hp0 hp1 hq0 hq1
            have hc : c = 1 + marks lq + marks rq := by omega
            subst hc hp0 hp1 hq0 hq1
            exact .nodeM x0 x1 hhs gl gr

/-! ## Part 2: 1-hole contexts & split-budget 8-track INDEX sufficiency -/

inductive Ctx (α : Type) : Type where
  | hole : Ctx α
  | nodeL : α → Ctx α → Tree α → Ctx α
  | nodeR : α → Tree α → Ctx α → Ctx α
  deriving DecidableEq, Repr

inductive CtxShape : Type where
  | hole : CtxShape
  | nodeL : CtxShape → Shape → CtxShape
  | nodeR : Shape → CtxShape → CtxShape
  deriving DecidableEq, Repr

def Ctx.shape {α : Type} : Ctx α → CtxShape
  | .hole => .hole
  | .nodeL _ c r => .nodeL c.shape r.shape
  | .nodeR _ l c => .nodeR l.shape c.shape

def Ctx.plug {α : Type} : Ctx α → Tree α → Tree α
  | .hole, t => t
  | .nodeL x c r, t => .node x (c.plug t) r
  | .nodeR x l c, t => .node x l (c.plug t)

def CtxShape.plug : CtxShape → Shape → Shape
  | .hole, S => S
  | .nodeL c r, S => .node (c.plug S) r
  | .nodeR l c, S => .node l (c.plug S)

theorem ctx_plug_shape {α : Type} (C : Ctx α) (t : Tree α) :
    (C.plug t).shape = C.shape.plug t.shape := by
  induction C with
  | hole => rfl
  | nodeL x c r ih => simp [Ctx.plug, Tree.shape, Ctx.shape, CtxShape.plug, ih]
  | nodeR x l c ih => simp [Ctx.plug, Tree.shape, Ctx.shape, CtxShape.plug, ih]

def CtxShape.sizeAdd : CtxShape → Nat
  | .hole => 0
  | .nodeL c r => 1 + c.sizeAdd + r.size
  | .nodeR l c => 1 + l.size + c.sizeAdd

theorem ctxShape_plug_size (C : CtxShape) (S : Shape) :
    (C.plug S).size = S.size + C.sizeAdd := by
  induction C with
  | hole => simp [CtxShape.plug, CtxShape.sizeAdd]
  | nodeL c r ih => simp only [CtxShape.plug, Shape.size, CtxShape.sizeAdd, ih]; omega
  | nodeR l c ih => simp only [CtxShape.plug, Shape.size, CtxShape.sizeAdd, ih]; omega

def CtxShape.sideHSLe (m : Nat) : CtxShape → Prop
  | .hole => True
  | .nodeL c r => c.sideHSLe m ∧ r.hs ≤ m
  | .nodeR l c => l.hs ≤ m ∧ c.sideHSLe m

theorem ctxShape_plug_hs_le {k : Nat} (hk : 1 ≤ k) (C : CtxShape) (S : Shape)
    (hC : C.sideHSLe (k - 1)) (hS : S.hs ≤ k) :
    (C.plug S).hs ≤ k := by
  induction C with
  | hole => exact hS
  | nodeL c r ih =>
    simp only [CtxShape.plug, Shape.hs]
    exact hsStep_le_of_le_pred hk (ih hC.1) hC.2
  | nodeR l c ih =>
    simp only [CtxShape.plug, Shape.hs]
    exact hsStep_le_of_pred_le hk hC.1 (ih hC.2)

def ctxMarks : Ctx Bool → Nat
  | .hole => 0
  | .nodeL b c r => (if b then 1 else 0) + ctxMarks c + marks r
  | .nodeR b l c => (if b then 1 else 0) + marks l + ctxMarks c

theorem marks_plug (Cq : Ctx Bool) (q : Tree Bool) :
    marks (Cq.plug q) = ctxMarks Cq + marks q := by
  induction Cq with
  | hole => simp [Ctx.plug, ctxMarks]
  | nodeL b c r ih => simp only [Ctx.plug, marks, ctxMarks, ih]; omega
  | nodeR b l c ih => simp only [Ctx.plug, marks, ctxMarks, ih]; omega

def blankCtx : CtxShape → Ctx Bool
  | .hole => .hole
  | .nodeL c r => .nodeL false (blankCtx c) (blankQuery r)
  | .nodeR l c => .nodeR false (blankQuery l) (blankCtx c)

theorem blankCtx_shape (C : CtxShape) : (blankCtx C).shape = C := by
  induction C with
  | hole => rfl
  | nodeL c r ih => simp [blankCtx, Ctx.shape, ih, blankQuery_shape]
  | nodeR l c ih => simp [blankCtx, Ctx.shape, ih, blankQuery_shape]

theorem blankCtx_marks (C : CtxShape) : ctxMarks (blankCtx C) = 0 := by
  induction C with
  | hole => rfl
  | nodeL c r ih => simp [blankCtx, ctxMarks, ih, blankQuery_marks]
  | nodeR l c ih => simp [blankCtx, ctxMarks, ih, blankQuery_marks]

def evalCtxU {Q Sym Out : Type} (A : MMAut Q Sym Out) : Ctx Sym → Q → Q
  | .hole, q => q
  | .nodeL x c r, q => A.stepU (evalCtxU A c q) (evalU A r) x
  | .nodeR x l c, q => A.stepU (evalU A l) (evalCtxU A c q) x

def evalCtxQ {Q Sym Out : Type} (A : MMAut Q Sym Out) : Ctx Sym → Ctx Bool → Q → Q
  | .hole, .hole, q => q
  | .nodeL x c r, .nodeL b cq rq, q =>
    if b then A.stepM (evalCtxQ A c cq q) (evalQ A r rq) x
    else A.stepU (evalCtxQ A c cq q) (evalQ A r rq) x
  | .nodeR x l c, .nodeR b lq cq, q =>
    if b then A.stepM (evalQ A l lq) (evalCtxQ A c cq q) x
    else A.stepU (evalQ A l lq) (evalCtxQ A c cq q) x
  | c, _, q => evalCtxU A c q

theorem evalQ_plug {Q Sym Out : Type} (A : MMAut Q Sym Out)
    (C : Ctx Sym) (Cq : Ctx Bool) (t : Tree Sym) (qt : Tree Bool)
    (hsh : C.shape = Cq.shape) :
    evalQ A (C.plug t) (Cq.plug qt) = evalCtxQ A C Cq (evalQ A t qt) := by
  induction C generalizing Cq with
  | hole =>
    cases Cq with
    | hole => rfl
    | nodeL _ _ _ => simp [Ctx.shape] at hsh
    | nodeR _ _ _ => simp [Ctx.shape] at hsh
  | nodeL x c r ih =>
    cases Cq with
    | hole => simp [Ctx.shape] at hsh
    | nodeR _ _ _ => simp [Ctx.shape] at hsh
    | nodeL b cq rq =>
      simp only [Ctx.shape, CtxShape.nodeL.injEq] at hsh
      cases b <;> simp [Ctx.plug, evalQ, evalCtxQ, ih cq hsh.1]
  | nodeR x l c ih =>
    cases Cq with
    | hole => simp [Ctx.shape] at hsh
    | nodeL _ _ _ => simp [Ctx.shape] at hsh
    | nodeR b lq cq =>
      simp only [Ctx.shape, CtxShape.nodeR.injEq] at hsh
      cases b <;> simp [Ctx.plug, evalQ, evalCtxQ, ih cq hsh.2]

theorem evalCtxQ_blankCtx {Q Sym Out : Type} (A : MMAut Q Sym Out) (C : Ctx Sym) (q : Q) :
    evalCtxQ A C (blankCtx C.shape) q = evalCtxU A C q := by
  induction C with
  | hole => rfl
  | nodeL x c r ih => simp [Ctx.shape, blankCtx, evalCtxQ, evalCtxU, ih, evalQ_blankQuery]
  | nodeR x l c ih => simp [Ctx.shape, blankCtx, evalCtxQ, evalCtxU, ih, evalQ_blankQuery]

-- Split-budget 8-track INDEX template at HS <= k (k >= 1) and mark budget <= d!
structure SplitIndexTemplate {Q Sym Out : Type} (A : MMAut Q Sym Out) (d k : Nat) where
  hk : 1 ≤ k
  Tb : Tree Sym
  qb : Tree Bool
  hTb_sh : Tb.shape = qb.shape
  hTb_hs : Tb.shape.hs ≤ k
  C0 : Ctx Sym
  C1 : Ctx Sym
  Cq : Ctx Bool
  hC_sh0 : C0.shape = Cq.shape
  hC_sh1 : C1.shape = Cq.shape
  hC_side : Cq.shape.sideHSLe (k - 1)
  Ctop : Ctx Sym
  qtop : Ctx Bool
  hTop_sh : Ctop.shape = qtop.shape
  hTop_side : qtop.shape.sideHSLe (k - 1)
  hbudget : marks qb + ctxMarks Cq + ctxMarks qtop ≤ d
  u : Q
  t0 : Q
  t1 : Q
  hu_init : evalQ A Tb qb = u
  hu_fix0 : evalCtxU A C0 u = u
  hu_fix1 : evalCtxU A C1 u = u
  hmid0 : evalCtxQ A C0 Cq u = t0
  hmid1 : evalCtxQ A C1 Cq u = t1
  ht0_fix0 : evalCtxU A C0 t0 = t0
  ht0_fix1 : evalCtxU A C1 t0 = t0
  ht1_fix0 : evalCtxU A C0 t1 = t1
  ht1_fix1 : evalCtxU A C1 t1 = t1
  hsep : A.out (evalCtxQ A Ctop qtop t0) ≠ A.out (evalCtxQ A Ctop qtop t1)

-- Stack `w` (head = top block, tail = lower blocks) onto bottom tree `Tb`, then wrap with `Ctop`!
def stackHist {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) : List Bool → Tree Sym
  | [] => T.Tb
  | b :: bs => (if b then T.C1 else T.C0).plug (stackHist T bs)

def indexTree {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (w : List Bool) : Tree Sym :=
  T.Ctop.plug (stackHist T w)

-- Clean blank-only stack query of height m (puts `T.qb` at bottom and `blankCtx` on all m blocks):
def stackQueryBlank {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) : Nat → Tree Bool
  | 0 => T.qb
  | m + 1 => (blankCtx T.Cq.shape).plug (stackQueryBlank T m)

-- Exact single-slot query targeting index `j < m` (0 = topmost block, m-1 = bottommost block):
def stackQueryAt {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) : Nat → Nat → Tree Bool
  | 0, _ => T.qb
  | m + 1, 0 => T.Cq.plug (stackQueryBlank T m)
  | m + 1, j + 1 => (blankCtx T.Cq.shape).plug (stackQueryAt T m j)

def indexQuery {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (m j : Nat) : Tree Bool :=
  T.qtop.plug (stackQueryAt T m j)

def stackShape {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) : Nat → Shape
  | 0 => T.Tb.shape
  | m + 1 => T.Cq.shape.plug (stackShape T m)

theorem stackHist_shape {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (w : List Bool) :
    (stackHist T w).shape = stackShape T w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [stackHist, stackShape, ctx_plug_shape, T.hC_sh0, T.hC_sh1, ih]

theorem stackQueryBlank_shape {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (m : Nat) :
    (stackQueryBlank T m).shape = stackShape T m := by
  induction m with
  | zero => exact T.hTb_sh.symm
  | succ m ih => simp [stackQueryBlank, stackShape, ctx_plug_shape, blankCtx_shape, ih]

theorem stackQueryAt_shape {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (m j : Nat) :
    (stackQueryAt T m j).shape = stackShape T m := by
  induction m generalizing j with
  | zero => exact T.hTb_sh.symm
  | succ m ih =>
    cases j with
    | zero => simp [stackQueryAt, stackShape, ctx_plug_shape, stackQueryBlank_shape]
    | succ j' => simp [stackQueryAt, stackShape, ctx_plug_shape, blankCtx_shape, ih j']

theorem stackShape_hs_le {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (m : Nat) :
    (stackShape T m).hs ≤ k := by
  induction m with
  | zero => exact T.hTb_hs
  | succ m ih => exact ctxShape_plug_hs_le T.hk T.Cq.shape (stackShape T m) T.hC_side ih

theorem stackShape_size {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (m : Nat) :
    (stackShape T m).size = T.Tb.shape.size + m * T.Cq.shape.sizeAdd := by
  induction m with
  | zero => simp [stackShape]
  | succ m ih =>
    simp only [stackShape, ctxShape_plug_size, ih, Nat.succ_mul]; omega

theorem stackQueryBlank_marks {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (m : Nat) :
    marks (stackQueryBlank T m) = marks T.qb := by
  induction m with
  | zero => rfl
  | succ m ih => simp [stackQueryBlank, marks_plug, blankCtx_marks, ih]

theorem stackQueryAt_marks_le {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (m j : Nat) :
    marks (stackQueryAt T m j) ≤ marks T.qb + ctxMarks T.Cq := by
  induction m generalizing j with
  | zero => simp [stackQueryAt]
  | succ m ih =>
    cases j with
    | zero => simp only [stackQueryAt, marks_plug, stackQueryBlank_marks]; omega
    | succ j' => simp only [stackQueryAt, marks_plug, blankCtx_marks]; have := ih j'; omega

theorem evalQ_stackBlank {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (w : List Bool) :
    evalQ A (stackHist T w) (stackQueryBlank T w.length) = T.u := by
  induction w with
  | nil => exact T.hu_init
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [stackHist, List.length_cons, stackQueryBlank, Bool.false_eq_true, ite_false]
      rw [evalQ_plug A T.C0 (blankCtx T.Cq.shape) _ _ (by rw [blankCtx_shape, T.hC_sh0]),
          ih, ← T.hC_sh0, evalCtxQ_blankCtx, T.hu_fix0]
    | true =>
      simp only [stackHist, List.length_cons, stackQueryBlank, ite_true]
      rw [evalQ_plug A T.C1 (blankCtx T.Cq.shape) _ _ (by rw [blankCtx_shape, T.hC_sh1]),
          ih, ← T.hC_sh1, evalCtxQ_blankCtx, T.hu_fix1]

theorem evalQ_stackAt {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (w : List Bool) (j : Nat) (hj : j < w.length) :
    evalQ A (stackHist T w) (stackQueryAt T w.length j) =
      if w[j] then T.t1 else T.t0 := by
  induction w generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      cases b with
      | false =>
        simp only [stackHist, List.length_cons, stackQueryAt, Bool.false_eq_true, ite_false, List.getElem_cons_zero]
        rw [evalQ_plug A T.C0 T.Cq _ _ T.hC_sh0, evalQ_stackBlank, T.hmid0]
      | true =>
        simp only [stackHist, List.length_cons, stackQueryAt, ite_true, List.getElem_cons_zero]
        rw [evalQ_plug A T.C1 T.Cq _ _ T.hC_sh1, evalQ_stackBlank, T.hmid1]
    | succ j' =>
      simp only [List.length_cons] at hj
      have hp := ih j' (by omega)
      cases b with
      | false =>
        simp only [stackHist, List.length_cons, stackQueryAt, Bool.false_eq_true, ite_false, List.getElem_cons_succ]
        rw [evalQ_plug A T.C0 (blankCtx T.Cq.shape) _ _ (by rw [blankCtx_shape, T.hC_sh0]),
            hp, ← T.hC_sh0, evalCtxQ_blankCtx]
        split <;> simp [T.ht0_fix0, T.ht1_fix0]
      | true =>
        simp only [stackHist, List.length_cons, stackQueryAt, ite_true, List.getElem_cons_succ]
        rw [evalQ_plug A T.C1 (blankCtx T.Cq.shape) _ _ (by rw [blankCtx_shape, T.hC_sh1]),
            hp, ← T.hC_sh1, evalCtxQ_blankCtx]
        split <;> simp [T.ht0_fix1, T.ht1_fix1]

-- Main Part 2 theorem: exact split-budget 8-track INDEX readout at HS <= k and budget <= d!
theorem multimark_split_index_sufficient {Q Sym Out : Type} {A : MMAut Q Sym Out} {d k : Nat}
    (T : SplitIndexTemplate A d k) (m : Nat) :
    let S := T.qtop.shape.plug (stackShape T m)
    let y0 := A.out (evalCtxQ A T.Ctop T.qtop T.t0)
    let y1 := A.out (evalCtxQ A T.Ctop T.qtop T.t1)
    y0 ≠ y1 ∧
    S.hs ≤ k ∧
    S.size = T.Tb.shape.size + T.qtop.shape.sizeAdd + m * T.Cq.shape.sizeAdd ∧
    (∀ w : List Bool, w.length = m → (indexTree T w).shape = S) ∧
    (∀ j : Nat, (indexQuery T m j).shape = S ∧ marks (indexQuery T m j) ≤ d) ∧
    (∀ (w : List Bool) (j : Nat) (hw : w.length = m) (hj : j < m),
      A.out (evalQ A (indexTree T w) (indexQuery T m j)) = if w[j]'(by omega) then y1 else y0) := by
  refine ⟨T.hsep, ?_, ?_, ?_, ?_, ?_⟩
  · exact ctxShape_plug_hs_le T.hk T.qtop.shape (stackShape T m) T.hTop_side (stackShape_hs_le T m)
  · rw [ctxShape_plug_size, stackShape_size]; omega
  · intro w hw
    simp [indexTree, ctx_plug_shape, T.hTop_sh, stackHist_shape, hw]
  · intro j
    refine ⟨by simp [indexQuery, ctx_plug_shape, stackQueryAt_shape], ?_⟩
    simp only [indexQuery, marks_plug]
    have h1 := stackQueryAt_marks_le T m j
    have h2 := T.hbudget
    omega
  · intro w j hw hj
    subst hw
    simp only [indexTree, indexQuery]
    rw [evalQ_plug A T.Ctop T.qtop _ _ T.hTop_sh, evalQ_stackAt T w j hj]
    cases w[j] <;> rfl

/-! ## Part 3: Budget-independent O(s^4) and O(s^2 + d) HS truncation for G4 -/

-- Exact cardinality of unordered pairs {(a, b) | 0 <= a <= b < n}: n * (n + 1) / 2!
def unordPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun a => (List.range (n - a)).map (fun d => (a, a + d)))

theorem unordPairs_length_double (n : Nat) : 2 * (unordPairs n).length = n * (n + 1) := by
  -- Use `aux m k = sum_{a=0}^{k-1} (m - a)` for k <= m:
  suffices aux : ∀ m k, k ≤ m →
      2 * ((List.range k).flatMap (fun a => (List.range (m - a)).map (fun d => (a, a + d)))).length
        = k * (2 * m + 1 - k) by
    have h := aux n n (Nat.le_refl n)
    unfold unordPairs
    have h1 : 2 * n + 1 - n = n + 1 := by omega
    rw [h1] at h
    exact h
  intro m k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
    have hprev := ih (by omega)
    have hsub1 : 2 * m + 1 - (k + 1) = (2 * m + 1 - k) - 1 := by omega
    have hge1 : 1 ≤ 2 * m + 1 - k := by omega
    -- Algebraic identity: k * (2m + 1 - k) + 2*(m - k) = (k + 1) * (2m - k)!
    have hmul1 : (k + 1) * (2 * m + 1 - (k + 1)) = k * (2 * m + 1 - (k + 1)) + (2 * m + 1 - (k + 1)) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : k * (2 * m + 1 - k) = k * (2 * m + 1 - (k + 1)) + k := by
      have : 2 * m + 1 - k = (2 * m + 1 - (k + 1)) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one]
    omega

theorem unordPairs_length (n : Nat) : (unordPairs n).length = n * (n + 1) / 2 := by
  have h := unordPairs_length_double n
  omega

theorem mem_unordPairs_of_le_lt {n a b : Nat} (hle : a ≤ b) (hb : b < n) :
    (a, b) ∈ unordPairs n := by
  simp only [unordPairs, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨a, by omega, b - a, by omega, ?_⟩
  have : a + (b - a) = b := by omega
  simp [this]

def canonPair (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

theorem canonPair_mem {n a b : Nat} (ha : a < n) (hb : b < n) :
    canonPair a b ∈ unordPairs n := by
  unfold canonPair
  split
  · exact mem_unordPairs_of_le_lt (by omega) hb
  · exact mem_unordPairs_of_le_lt (by omega) ha

theorem canonPair_eq_iff {a₁ b₁ a₂ b₂ : Nat} :
    canonPair a₁ b₁ = canonPair a₂ b₂ ↔ (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  unfold canonPair
  split <;> split <;> constructor <;> intro h
  · simp only [Prod.mk.injEq] at h; exact Or.inl h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have : a₁ = b₁ := by omega
      subst this; rfl
  · simp only [Prod.mk.injEq] at h; exact Or.inr ⟨h.1, h.2⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · rfl
  · simp only [Prod.mk.injEq] at h; exact Or.inr ⟨h.2, h.1⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · rfl
  · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨h.2, h.1⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega

-- Pairwise-distinct list contained in `U` has length <= U.length:
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hlen_er : (ys.erase a).length + 1 = ys.length := by
      have h1 := List.length_erase_of_mem ha
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    have hle := ih (ys.erase a) hnd.2 (fun x hx =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← h]; exact hx))).mpr
        (hsub x (List.mem_cons_of_mem a hx)))
    simp only [List.length_cons]; omega

-- Unordered pair keys for G4 nodes over `Fin s`:
def encodeStatePair {s : Nat} (p q : Fin s) : Nat := p.val * s + q.val

theorem encodeStatePair_lt {s : Nat} (p q : Fin s) : encodeStatePair p q < s * s := by
  unfold encodeStatePair
  have hp := p.isLt; have hq := q.isLt
  have h1 : (p.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s hp
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem encodeStatePair_inj {s : Nat} {p₁ q₁ p₂ q₂ : Fin s}
    (h : encodeStatePair p₁ q₁ = encodeStatePair p₂ q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  unfold encodeStatePair at h
  have hq1 := q₁.isLt; have hq2 := q₂.isLt
  have hp_eq : p₁.val = p₂.val := by
    by_cases hlt : p₁.val < p₂.val
    · have : (p₁.val + 1) * s ≤ p₂.val * s := Nat.mul_le_mul_right s hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · by_cases hgt : p₂.val < p₁.val
      · have : (p₂.val + 1) * s ≤ p₁.val * s := Nat.mul_le_mul_right s hgt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · omega
  have hq_eq : q₁.val = q₂.val := by rw [hp_eq] at h; omega
  exact ⟨Fin.ext hp_eq, Fin.ext hq_eq⟩

def g4UnmarkedKey {s : Nat} {Sym Out : Type} (A : MMAut (Fin s) Sym Out)
    (T0 T1 : Tree Sym) : Nat × Nat :=
  canonPair (evalU A T0).val (evalU A T1).val

def g4MarkedKey {s : Nat} {Sym Out : Type} (A : MMAut (Fin s) Sym Out)
    (T0 T1 : Tree Sym) (q : Tree Bool) : Nat × Nat :=
  canonPair (encodeStatePair (evalU A T0) (evalQ A T0 q))
            (encodeStatePair (evalU A T1) (evalQ A T1 q))

-- Synchronized G4 witness triple (same-shape T0, T1, q):
inductive G4Tree (Sym : Type) : Type where
  | leaf : Sym → Sym → Bool → G4Tree Sym
  | node : Sym → Sym → Bool → G4Tree Sym → G4Tree Sym → G4Tree Sym
  deriving DecidableEq, Repr

def G4Tree.t0 {Sym : Type} : G4Tree Sym → Tree Sym
  | .leaf x0 _ _ => .leaf x0
  | .node x0 _ _ l r => .node x0 l.t0 r.t0

def G4Tree.t1 {Sym : Type} : G4Tree Sym → Tree Sym
  | .leaf _ x1 _ => .leaf x1
  | .node _ x1 _ l r => .node x1 l.t1 r.t1

def G4Tree.q {Sym : Type} : G4Tree Sym → Tree Bool
  | .leaf _ _ b => .leaf b
  | .node _ _ b l r => .node b l.q r.q

def G4Tree.swap {Sym : Type} : G4Tree Sym → G4Tree Sym
  | .leaf x0 x1 b => .leaf x1 x0 b
  | .node x0 x1 b l r => .node x1 x0 b l.swap r.swap

theorem g4Tree_shapes {Sym : Type} (G : G4Tree Sym) :
    G.t0.shape = G.q.shape ∧ G.t1.shape = G.q.shape := by
  induction G with
  | leaf _ _ _ => exact ⟨rfl, rfl⟩
  | node _ _ _ l r ihl ihr => simp [G4Tree.t0, G4Tree.t1, G4Tree.q, Tree.shape, ihl, ihr]

theorem g4Tree_swap_t0 {Sym : Type} (G : G4Tree Sym) : G.swap.t0 = G.t1 := by
  induction G with
  | leaf _ _ _ => rfl
  | node _ _ _ l r ihl ihr => simp [G4Tree.swap, G4Tree.t0, G4Tree.t1, ihl, ihr]

theorem g4Tree_swap_t1 {Sym : Type} (G : G4Tree Sym) : G.swap.t1 = G.t0 := by
  induction G with
  | leaf _ _ _ => rfl
  | node _ _ _ l r ihl ihr => simp [G4Tree.swap, G4Tree.t0, G4Tree.t1, ihl, ihr]

theorem g4Tree_swap_q {Sym : Type} (G : G4Tree Sym) : G.swap.q = G.q := by
  induction G with
  | leaf _ _ _ => rfl
  | node _ _ _ l r ihl ihr => simp [G4Tree.swap, G4Tree.q, ihl, ihr]

def G4Tree.ofTriple {Sym : Type} : (T0 T1 : Tree Sym) → (q : Tree Bool) →
    T0.shape = q.shape → T1.shape = q.shape → G4Tree Sym
  | .leaf x0, .leaf x1, .leaf b, _, _ => .leaf x0 x1 b
  | .node x0 l0 r0, .node x1 l1 r1, .node b lq rq, h0, h1 =>
    .node x0 x1 b
      (ofTriple l0 l1 lq (by simp [Tree.shape] at h0; exact h0.1) (by simp [Tree.shape] at h1; exact h1.1))
      (ofTriple r0 r1 rq (by simp [Tree.shape] at h0; exact h0.2) (by simp [Tree.shape] at h1; exact h1.2))
  | .leaf x0, .leaf x1, .node _ _ _, h0, _ => by simp [Tree.shape] at h0
  | .leaf x0, .node _ _ _, .leaf _, _, h1 => by simp [Tree.shape] at h1
  | .leaf x0, .node _ _ _, .node _ _ _, h0, _ => by simp [Tree.shape] at h0
  | .node _ _ _, .leaf _, .leaf _, h0, _ => by simp [Tree.shape] at h0
  | .node _ _ _, .leaf _, .node _ _ _, _, h1 => by simp [Tree.shape] at h1
  | .node _ _ _, .node _ _ _, .leaf _, h0, _ => by simp [Tree.shape] at h0

theorem g4Tree_ofTriple_proj {Sym : Type} (T0 T1 : Tree Sym) (q : Tree Bool)
    (h0 : T0.shape = q.shape) (h1 : T1.shape = q.shape) :
    let G := G4Tree.ofTriple T0 T1 q h0 h1
    G.t0 = T0 ∧ G.t1 = T1 ∧ G.q = q := by
  induction q generalizing T0 T1 with
  | leaf b =>
    cases T0 with
    | node _ _ _ => simp [Tree.shape] at h0
    | leaf x0 =>
      cases T1 with
      | node _ _ _ => simp [Tree.shape] at h1
      | leaf x1 => exact ⟨rfl, rfl, rfl⟩
  | node b lq rq ihl ihr =>
    cases T0 with
    | leaf _ => simp [Tree.shape] at h0
    | node x0 l0 r0 =>
      cases T1 with
      | leaf _ => simp [Tree.shape] at h1
      | node x1 l1 r1 =>
        simp only [Tree.shape, Shape.node.injEq] at h0 h1
        have hl := ihl l0 l1 h0.1 h1.1
        have hr := ihr r0 r1 h0.2 h1.2
        exact ⟨by simp [G4Tree.ofTriple, G4Tree.t0, hl.1, hr.1],
               by simp [G4Tree.ofTriple, G4Tree.t1, hl.2.1, hr.2.1],
               by simp [G4Tree.ofTriple, G4Tree.q, hl.2.2, hr.2.2]⟩

def G4Tree.size {Sym : Type} : G4Tree Sym → Nat
  | .leaf _ _ _ => 1
  | .node _ _ _ l r => 1 + l.size + r.size

theorem g4Tree_size_eq {Sym : Type} (G : G4Tree Sym) : G.size = G.q.shape.size := by
  induction G with
  | leaf _ _ _ => rfl
  | node _ _ _ l r ihl ihr => simp [G4Tree.size, G4Tree.q, Tree.shape, Shape.size, ihl, ihr]

-- Strict subtree relation on G4Tree!
inductive StrictSub {Sym : Type} : G4Tree Sym → G4Tree Sym → Prop where
  | left (x0 x1 b l r) : StrictSub l (.node x0 x1 b l r)
  | right (x0 x1 b l r) : StrictSub r (.node x0 x1 b l r)
  | transL (x0 x1 b l r sub) : StrictSub sub l → StrictSub sub (.node x0 x1 b l r)
  | transR (x0 x1 b l r sub) : StrictSub sub r → StrictSub sub (.node x0 x1 b l r)

theorem strictSub_size_lt {Sym : Type} {sub G : G4Tree Sym} (h : StrictSub sub G) :
    sub.size < G.size := by
  induction h with
  | left _ _ _ l r => simp only [G4Tree.size]; omega
  | right _ _ _ l r => simp only [G4Tree.size]; omega
  | transL _ _ _ l r _ _ ih => simp only [G4Tree.size]; omega
  | transR _ _ _ l r _ _ ih => simp only [G4Tree.size]; omega

theorem strictSub_marks_le {Sym : Type} {sub G : G4Tree Sym} (h : StrictSub sub G) :
    marks sub.q ≤ marks G.q := by
  induction h with
  | left _ _ b l r => simp only [G4Tree.q, marks]; omega
  | right _ _ b l r => simp only [G4Tree.q, marks]; omega
  | transL _ _ b l r _ _ ih => simp only [G4Tree.q, marks]; omega
  | transR _ _ b l r _ _ ih => simp only [G4Tree.q, marks]; omega

-- A `G4Tree` is size-minimal for its root 4-tuple and cost bound `c` iff no strictly smaller
-- G4Tree realizes the SAME root 4-tuple with `marks <= marks G.q`!
def IsSizeMin {s : Nat} {Sym Out : Type} (A : MMAut (Fin s) Sym Out) (G : G4Tree Sym) : Prop :=
  ∀ G' : G4Tree Sym,
    marks G'.q ≤ marks G.q →
    evalU A G'.t0 = evalU A G.t0 →
    evalU A G'.t1 = evalU A G.t1 →
    evalQ A G'.t0 G'.q = evalQ A G.t0 G.q →
    evalQ A G'.t1 G'.q = evalQ A G.t1 G.q →
    G.size ≤ G'.size

theorem isSizeMin_left {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    {x0 x1 b l r} (hmin : IsSizeMin A (.node x0 x1 b l r)) : IsSizeMin A l := by
  intro l' hml hp0 hp1 hq0 hq1
  have h := hmin (.node x0 x1 b l' r)
    (by simp only [G4Tree.q, marks]; omega)
    (by simp [G4Tree.t0, evalU, hp0])
    (by simp [G4Tree.t1, evalU, hp1])
    (by cases b <;> simp [G4Tree.t0, G4Tree.q, evalQ, hq0])
    (by cases b <;> simp [G4Tree.t1, G4Tree.q, evalQ, hq1])
  simp only [G4Tree.size] at h; omega

theorem isSizeMin_right {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    {x0 x1 b l r} (hmin : IsSizeMin A (.node x0 x1 b l r)) : IsSizeMin A r := by
  intro r' hmr hp0 hp1 hq0 hq1
  have h := hmin (.node x0 x1 b l r')
    (by simp only [G4Tree.q, marks]; omega)
    (by simp [G4Tree.t0, evalU, hp0])
    (by simp [G4Tree.t1, evalU, hp1])
    (by cases b <;> simp [G4Tree.t0, G4Tree.q, evalQ, hq0])
    (by cases b <;> simp [G4Tree.t1, G4Tree.q, evalQ, hq1])
  simp only [G4Tree.size] at h; omega

-- Key pruning property of `IsSizeMin`: NO strict subtree can share the same marked key
-- (or same unmarked key when the ancestor is unmarked)!
theorem isSizeMin_no_same_markedKey {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    {G sub : G4Tree Sym} (hmin : IsSizeMin A G) (hsub : StrictSub sub G) :
    g4MarkedKey A sub.t0 sub.t1 sub.q ≠ g4MarkedKey A G.t0 G.t1 G.q := by
  intro hkey
  unfold g4MarkedKey at hkey
  have hlt := strictSub_size_lt hsub
  have hm := strictSub_marks_le hsub
  rcases canonPair_eq_iff.mp hkey with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ⟨hp0, hq0⟩ := encodeStatePair_inj h1
    have ⟨hp1, hq1⟩ := encodeStatePair_inj h2
    have hge := hmin sub hm hp0 hp1 hq0 hq1
    omega
  · have ⟨hp0, hq0⟩ := encodeStatePair_inj h1
    have ⟨hp1, hq1⟩ := encodeStatePair_inj h2
    have hge := hmin sub.swap
      (by rw [g4Tree_swap_q]; exact hm)
      (by rw [g4Tree_swap_t0]; exact hp1)
      (by rw [g4Tree_swap_t1]; exact hp0)
      (by rw [g4Tree_swap_t0, g4Tree_swap_q]; exact hq1)
      (by rw [g4Tree_swap_t1, g4Tree_swap_q]; exact hq0)
    have hsz : sub.swap.size = sub.size := by
      rw [g4Tree_size_eq, g4Tree_size_eq, g4Tree_swap_q]
    omega

theorem isSizeMin_no_same_unmarkedKey {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    {G sub : G4Tree Sym} (hmin : IsSizeMin A G) (hsub : StrictSub sub G) (hmG : marks G.q = 0) :
    g4UnmarkedKey A sub.t0 sub.t1 ≠ g4UnmarkedKey A G.t0 G.t1 := by
  intro hkey
  have hm_sub : marks sub.q = 0 := by have := strictSub_marks_le hsub; omega
  have hGsh := g4Tree_shapes G
  have hSsh := g4Tree_shapes sub
  have heqG0 := evalQ_eq_evalU_of_marks_zero A G.t0 G.q hGsh.1 hmG
  have heqG1 := evalQ_eq_evalU_of_marks_zero A G.t1 G.q hGsh.2 hmG
  have heqS0 := evalQ_eq_evalU_of_marks_zero A sub.t0 sub.q hSsh.1 hm_sub
  have heqS1 := evalQ_eq_evalU_of_marks_zero A sub.t1 sub.q hSsh.2 hm_sub
  apply isSizeMin_no_same_markedKey hmin hsub
  unfold g4MarkedKey
  rw [heqS0, heqS1, heqG0, heqG1]
  unfold g4UnmarkedKey at hkey
  rcases canonPair_eq_iff.mp hkey with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp0 : evalU A sub.t0 = evalU A G.t0 := Fin.ext h1
    have hp1 : evalU A sub.t1 = evalU A G.t1 := Fin.ext h2
    rw [hp0, hp1]
  · have hp0 : evalU A sub.t0 = evalU A G.t1 := Fin.ext h1
    have hp1 : evalU A sub.t1 = evalU A G.t0 := Fin.ext h2
    rw [hp0, hp1]
    exact canonPair_eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

-- Height bound via root-to-leaf path extraction!
-- For ANY size-minimal G4Tree, there is a root-to-leaf path of length `height + 1` nodes;
-- EVERY node along the path has a distinct `g4MarkedKey` (if marked) or `g4UnmarkedKey` (if unmarked)!
private theorem exists_longest_chain {Sym : Type} (G : G4Tree Sym) :
    ∃ chain : List (G4Tree Sym),
      chain.length = G.q.shape.height + 1 ∧
      chain.Pairwise (fun anc desc => StrictSub desc anc) ∧
      (∀ x ∈ chain, x = G ∨ StrictSub x G) := by
  induction G with
  | leaf x0 x1 b =>
    refine ⟨[.leaf x0 x1 b], by simp [G4Tree.q, Tree.shape, Shape.height],
            by simp, fun x hx => by simp at hx; exact Or.inl hx⟩
  | node x0 x1 b l r ihl ihr =>
    obtain ⟨cl, hlenL, hpwL, hsubL⟩ := ihl
    obtain ⟨cr, hlenR, hpwR, hsubR⟩ := ihr
    by_cases hge : r.q.shape.height ≤ l.q.shape.height
    · refine ⟨.node x0 x1 b l r :: cl, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hlenL, G4Tree.q, Tree.shape, Shape.height]; omega
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hpwL⟩
        rcases hsubL x hx with rfl | hs
        · exact .left x0 x1 b x r
        · exact .transL x0 x1 b l r x hs
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases hsubL x hx' with rfl | hs
          · exact Or.inr (.left x0 x1 b x r)
          · exact Or.inr (.transL x0 x1 b l r x hs)
    · refine ⟨.node x0 x1 b l r :: cr, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hlenR, G4Tree.q, Tree.shape, Shape.height]; omega
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hpwR⟩
        rcases hsubR x hx with rfl | hs
        · exact .right x0 x1 b l x
        · exact .transR x0 x1 b l r x hs
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases hsubR x hx' with rfl | hs
          · exact Or.inr (.right x0 x1 b l x)
          · exact Or.inr (.transR x0 x1 b l r x hs)

private theorem isSizeMin_of_strictSub {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    {sub G : G4Tree Sym} (hmin : IsSizeMin A G) (hsub : StrictSub sub G) : IsSizeMin A sub := by
  induction hsub with
  | left _ _ _ _ _ => exact isSizeMin_left hmin
  | right _ _ _ _ _ => exact isSizeMin_right hmin
  | transL _ _ _ _ _ _ _ ih => exact ih (isSizeMin_left hmin)
  | transR _ _ _ _ _ _ _ ih => exact ih (isSizeMin_right hmin)

private theorem pairwise_map_ne_of_strictSub {α β : Type} (f : α → β) (P : α → Prop)
    (rel : α → α → Prop) (hneq : ∀ a b, P a → rel b a → f b ≠ f a)
    (L : List α) (hP : ∀ x ∈ L, P x) (hpw : L.Pairwise (fun a b => rel b a)) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    rw [List.pairwise_cons] at hpw
    refine ⟨?_, ih (fun x hx => hP x (List.mem_cons_of_mem a hx)) hpw.2⟩
    rintro ⟨b, hb, hfab⟩
    exact hneq a b (hP a List.mem_cons_self) (hpw.1 b hb) hfab

-- Bound 1: Every UNMARKED size-minimal G4Tree has height + 1 <= s*(s+1)/2!
theorem isSizeMin_unmarked_height_le {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    (G : G4Tree Sym) (hmin : IsSizeMin A G) (hm0 : marks G.q = 0) :
    G.q.shape.height + 1 ≤ s * (s + 1) / 2 := by
  obtain ⟨chain, hlen, hpw, hsub⟩ := exists_longest_chain G
  have hP : ∀ x ∈ chain, IsSizeMin A x ∧ marks x.q = 0 := by
    intro x hx
    rcases hsub x hx with rfl | hs
    · exact ⟨hmin, hm0⟩
    · have hm_x : marks x.q = 0 := by have := strictSub_marks_le hs; omega
      exact ⟨isSizeMin_of_strictSub hmin hs, hm_x⟩
  have hnd : (chain.map (fun x => g4UnmarkedKey A x.t0 x.t1)).Nodup :=
    pairwise_map_ne_of_strictSub
      (fun x => g4UnmarkedKey A x.t0 x.t1)
      (fun x => IsSizeMin A x ∧ marks x.q = 0)
      StrictSub
      (fun a b ha hs => isSizeMin_no_same_unmarkedKey ha.1 hs ha.2)
      chain hP hpw
  have hle := nodup_length_le_of_subset _ (unordPairs s) hnd (by
    intro k hk
    simp only [List.mem_map] at hk
    obtain ⟨x, _, rfl⟩ := hk
    exact canonPair_mem (evalU A x.t0).isLt (evalU A x.t1).isLt)
  rw [List.length_map, hlen, unordPairs_length] at hle
  exact hle

-- Bound 2: EVERY size-minimal G4Tree (regardless of mark count c!) has
-- height + 1 <= s*(s+1)/2 + s^2*(s^2+1)/2!
private theorem pairwise_filter {α : Type} {R : α → α → Prop} (p : α → Bool)
    {L : List α} (h : L.Pairwise R) : (L.filter p).Pairwise R := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    simp only [List.filter_cons]
    split
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => h.1 b (List.mem_filter.mp hb).1, ih h.2⟩
    · exact ih h.2

private theorem length_eq_filter_add_not {α : Type} (p : α → Bool) (L : List α) :
    L.length = (L.filter p).length + (L.filter (fun x => !p x)).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, List.filter_cons]
    cases p a <;> simp <;> omega

theorem isSizeMin_general_height_le {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    (G : G4Tree Sym) (hmin : IsSizeMin A G) :
    G.q.shape.height + 1 ≤ s * (s + 1) / 2 + (s * s) * (s * s + 1) / 2 := by
  obtain ⟨chain, hlen, hpw, hsub⟩ := exists_longest_chain G
  have hmin_all : ∀ x ∈ chain, IsSizeMin A x := by
    intro x hx
    rcases hsub x hx with rfl | hs
    · exact hmin
    · exact isSizeMin_of_strictSub hmin hs
  let isUnm : G4Tree Sym → Bool := fun x => decide (marks x.q = 0)
  let cU := chain.filter isUnm
  let cM := chain.filter (fun x => !isUnm x)
  have hsplit : chain.length = cU.length + cM.length := length_eq_filter_add_not isUnm chain
  -- Unmarked nodes on chain have distinct unmarked keys => length <= s*(s+1)/2!
  have hndU : (cU.map (fun x => g4UnmarkedKey A x.t0 x.t1)).Nodup :=
    pairwise_map_ne_of_strictSub
      (fun x => g4UnmarkedKey A x.t0 x.t1)
      (fun x => IsSizeMin A x ∧ marks x.q = 0)
      StrictSub
      (fun a b ha hs => isSizeMin_no_same_unmarkedKey ha.1 hs ha.2)
      cU
      (fun x hx => by
        have hm := List.mem_filter.mp hx
        exact ⟨hmin_all x hm.1, of_decide_eq_true hm.2⟩)
      (pairwise_filter isUnm hpw)
  have hleU := nodup_length_le_of_subset _ (unordPairs s) hndU (by
    intro k hk; simp only [List.mem_map] at hk; obtain ⟨x, _, rfl⟩ := hk
    exact canonPair_mem (evalU A x.t0).isLt (evalU A x.t1).isLt)
  rw [List.length_map, unordPairs_length] at hleU
  -- Marked nodes on chain have distinct marked keys => length <= (s*s)*(s*s+1)/2!
  have hndM : (cM.map (fun x => g4MarkedKey A x.t0 x.t1 x.q)).Nodup :=
    pairwise_map_ne_of_strictSub
      (fun x => g4MarkedKey A x.t0 x.t1 x.q)
      (fun x => IsSizeMin A x)
      StrictSub
      (fun a b ha hs => isSizeMin_no_same_markedKey ha hs)
      cM
      (fun x hx => hmin_all x (List.mem_filter.mp hx).1)
      (pairwise_filter (fun x => !isUnm x) hpw)
  have hleM := nodup_length_le_of_subset _ (unordPairs (s * s)) hndM (by
    intro k hk; simp only [List.mem_map] at hk; obtain ⟨x, _, rfl⟩ := hk
    exact canonPair_mem
      (encodeStatePair_lt (evalU A x.t0) (evalQ A x.t0 x.q))
      (encodeStatePair_lt (evalU A x.t1) (evalQ A x.t1 x.q)))
  rw [List.length_map, unordPairs_length] at hleM
  omega

-- Bound 3: Combining `isSizeMin_unmarked_height_le` + `hs_le_unmarked_plus_marks`
-- yields `HS <= s*(s+1)/2 - 1 + marks G.q`!
private theorem isSizeMin_allUnmarkedHSLe {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    (G : G4Tree Sym) (hmin : IsSizeMin A G) :
    AllUnmarkedHSLe (s * (s + 1) / 2 - 1) G.q := by
  induction G with
  | leaf x0 x1 b =>
    simp only [G4Tree.q, AllUnmarkedHSLe]; intro _; omega
  | node x0 x1 b l r ihl ihr =>
    refine ⟨?_, ihl (isSizeMin_left hmin), ihr (isSizeMin_right hmin)⟩
    intro hm0
    have hh := isSizeMin_unmarked_height_le (.node x0 x1 b l r) hmin hm0
    have hhs := hs_le_height (G4Tree.node x0 x1 b l r).q.shape
    dsimp only [G4Tree.q] at hh hhs
    omega

theorem isSizeMin_hs_le_quad_plus_marks {s : Nat} {Sym Out : Type} {A : MMAut (Fin s) Sym Out}
    (G : G4Tree Sym) (hmin : IsSizeMin A G) :
    G.q.shape.hs ≤ s * (s + 1) / 2 - 1 + marks G.q :=
  hs_le_unmarked_plus_marks (s * (s + 1) / 2 - 1) G.q (isSizeMin_allUnmarkedHSLe G hmin)

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  suffices aux : ∀ B, (∃ n, n ≤ B ∧ P n) → ∃ m, P m ∧ ∀ k, P k → m ≤ k by
    obtain ⟨n, hn⟩ := h
    exact aux n ⟨n, Nat.le_refl n, hn⟩
  intro B
  induction B with
  | zero =>
    rintro ⟨n, hle, hn⟩
    have h0 : n = 0 := by omega
    subst h0
    exact ⟨0, hn, fun k _ => Nat.zero_le k⟩
  | succ B ih =>
    intro hex
    by_cases hlt : ∃ n, n ≤ B ∧ P n
    · exact ih hlt
    · obtain ⟨n, hle, hn⟩ := hex
      have heq : n = B + 1 := by
        by_cases hleB : n ≤ B
        · exact False.elim (hlt ⟨n, hleB, hn⟩)
        · omega
      subst heq
      exact ⟨B + 1, hn, fun k hk => by
        by_cases hkB : k ≤ B
        · exact False.elim (hlt ⟨k, hkB, hk⟩)
        · omega⟩

-- Main Part 3 theorem: BOTH O(s^2 + c) AND budget-independent O(s^4) HS truncation for G4Layer!
theorem g4_exists_bounded_hs_witness {s : Nat} {Sym Out : Type} (A : MMAut (Fin s) Sym Out)
    {k c : Nat} {p0 p1 q0 q1 : Fin s} (h : G4Layer A k c p0 p1 q0 q1) :
    ∃ c' : Nat,
      c' ≤ c ∧
      G4Layer A (min (s * (s + 1) / 2 - 1 + c) (s * (s + 1) / 2 + (s * s) * (s * s + 1) / 2 - 1))
              c' p0 p1 q0 q1 := by
  classical
  obtain ⟨T0, T1, q, h0, h1, _, hm, hp0, hp1, hq0, hq1⟩ := (g4Layer_iff_realizable A k c p0 p1 q0 q1).mp h
  let P : Nat → Prop := fun sz =>
    ∃ G : G4Tree Sym,
      G.size = sz ∧ marks G.q ≤ c ∧
      evalU A G.t0 = p0 ∧ evalU A G.t1 = p1 ∧ evalQ A G.t0 G.q = q0 ∧ evalQ A G.t1 G.q = q1
  have hex : ∃ sz, P sz := by
    let G0 := G4Tree.ofTriple T0 T1 q h0 h1
    have hproj := g4Tree_ofTriple_proj T0 T1 q h0 h1
    exact ⟨G0.size, G0, rfl, by rw [hproj.2.2, hm]; exact Nat.le_refl c,
           by rw [hproj.1]; exact hp0, by rw [hproj.2.1]; exact hp1,
           by rw [hproj.1, hproj.2.2]; exact hq0, by rw [hproj.2.1, hproj.2.2]; exact hq1⟩
  obtain ⟨szMin, ⟨G, hszG, hmc, hGp0, hGp1, hGq0, hGq1⟩, hminNat⟩ := exists_min_nat P hex
  have hmin : IsSizeMin A G := by
    intro G' hm' hp0' hp1' hq0' hq1'
    have hP' : P G'.size := ⟨G', rfl, Nat.le_trans hm' hmc,
      hp0'.trans hGp0, hp1'.trans hGp1, hq0'.trans hGq0, hq1'.trans hGq1⟩
    have hle : szMin ≤ G'.size := hminNat G'.size hP'
    omega
  have hhs1 : G.q.shape.hs ≤ s * (s + 1) / 2 - 1 + c :=
    Nat.le_trans (isSizeMin_hs_le_quad_plus_marks G hmin) (by omega)
  have hhs2 : G.q.shape.hs ≤ s * (s + 1) / 2 + (s * s) * (s * s + 1) / 2 - 1 := by
    have hh := isSizeMin_general_height_le G hmin
    have hle := hs_le_height G.q.shape
    omega
  have hGsh := g4Tree_shapes G
  refine ⟨marks G.q, hmc, ?_⟩
  rw [g4Layer_iff_realizable]
  refine ⟨G.t0, G.t1, G.q, hGsh.1, hGsh.2, ?_, rfl, hGp0, hGp1, hGq0, hGq1⟩
  rw [hGsh.1]
  exact Nat.le_min.mpr ⟨hhs1, hhs2⟩

/-! ## Axiom audit -/
#print axioms hs_le_unmarked_plus_marks
#print axioms g1Layer_iff_realizable
#print axioms g4Layer_iff_realizable
#print axioms multimark_split_index_sufficient
#print axioms g4_exists_bounded_hs_witness

end MultiMarkTemplate
