import Std
/- No mathlib. Standalone formalization for SCPmath Phase 5 (T5.2, T5.4, T5.9):
   1. General total deterministic bottom-up tree automaton over arbitrary finite
      history alphabet Sym, query alphabet QSym (with blank symbol), state type Q,
      and output type Out, with arbitrary mark budget d >= 1.
   2. One-hole history/query contexts, mark counts, exact Horton-Strahler tracking
      (evalCtxHS, maxSideHS), and HS stability under arbitrary repetition.
   3. Exact soundness & completeness of the HS-stratified 5-state ground relation
      `G5Layer A h` (3 same-shape histories + 1 common query, HS <= h).
   4. Split-budget 7-track `Type 1` sufficiency (for arbitrary d >= 1 and HS <= k):
      constructs m + 1 same-shape trees of linear size and HS <= k with pairwise
      distinct d-mark answer tables (establishing B_{A,d,<=k}(N) = Omega(log N)).
   5. Split-budget 9-track `Type 3` (`GT`) sufficiency (for arbitrary d >= 1 and HS <= k):
      constructs an exact lower-triangular Greater-Than matrix of size m/2 on
      same-shape trees of HS <= k (feeding directly into T5.4's Fano lower bound
      for public-coin randomized Omega_eps(log N) space). -/
namespace Type1TreeIDA
set_option maxHeartbeats 4000000

/-! ## Shapes, HS, trees, and single-hole contexts -/

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

def Shape.size : Shape → Nat
  | .leaf => 1
  | .node l r => 1 + l.size + r.size

def hsStep (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

def Shape.hs : Shape → Nat
  | .leaf => 0
  | .node l r => hsStep l.hs r.hs

theorem hsStep_comm (a b : Nat) : hsStep a b = hsStep b a := by
  unfold hsStep
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h', Nat.max_comm]

theorem hsStep_le_iff (a b k : Nat) :
    hsStep a b ≤ k ↔ 1 ≤ k ∧ a ≤ k ∧ b ≤ k ∧ (a < k ∨ b < k) := by
  unfold hsStep; split <;> omega

theorem hsStep_mono_left {a₁ a₂ : Nat} (b : Nat) (h : a₁ ≤ a₂) :
    hsStep a₁ b ≤ hsStep a₂ b := by
  unfold hsStep; split <;> split <;> omega

theorem hsStep_le_max_succ (a b : Nat) : hsStep a b ≤ max a (b + 1) := by
  unfold hsStep; split <;> omega

theorem hs_zero_iff_leaf (s : Shape) : s.hs = 0 ↔ s = .leaf := by
  cases s with
  | leaf => simp [Shape.hs]
  | node l r =>
    simp only [Shape.hs, reduceCtorEq, iff_false]
    unfold hsStep; split <;> omega

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def Tree.zip {α β : Type} : Tree α → Tree β → Option (Tree (α × β))
  | .leaf a, .leaf b => some (.leaf (a, b))
  | .node a l₁ r₁, .node b l₂ r₂ =>
    match Tree.zip l₁ l₂, Tree.zip r₁ r₂ with
    | some l, some r => some (.node (a, b) l r)
    | _, _ => none
  | _, _ => none

-- Single-hole shape context (bottom-up list of steps: hole is innermost!)
inductive ShapeCtx where
  | hole : ShapeCtx
  | stepL (ctx : ShapeCtx) (rightSide : Shape) : ShapeCtx
  | stepR (leftSide : Shape) (ctx : ShapeCtx) : ShapeCtx
  deriving DecidableEq

def ShapeCtx.plug : ShapeCtx → Shape → Shape
  | .hole, s => s
  | .stepL c r, s => .node (c.plug s) r
  | .stepR l c, s => .node l (c.plug s)

def ShapeCtx.addedSize : ShapeCtx → Nat
  | .hole => 0
  | .stepL c r => 1 + c.addedSize + r.size
  | .stepR l c => 1 + l.size + c.addedSize

theorem ShapeCtx.plug_size (c : ShapeCtx) (s : Shape) :
    (c.plug s).size = s.size + c.addedSize := by
  induction c with
  | hole => simp [ShapeCtx.plug, ShapeCtx.addedSize]
  | stepL c r ih => simp only [ShapeCtx.plug, Shape.size, ShapeCtx.addedSize, ih]; omega
  | stepR l c ih => simp only [ShapeCtx.plug, Shape.size, ShapeCtx.addedSize, ih]; omega

theorem ShapeCtx.addedSize_pos_of_ne_hole {c : ShapeCtx} (hne : c ≠ .hole) :
    1 ≤ c.addedSize := by
  cases c with
  | hole => exact absurd rfl hne
  | stepL _ _ => simp [ShapeCtx.addedSize]; omega
  | stepR _ _ => simp [ShapeCtx.addedSize]; omega

def ShapeCtx.evalHS : ShapeCtx → Nat → Nat
  | .hole, h => h
  | .stepL c r, h => hsStep (c.evalHS h) r.hs
  | .stepR l c, h => hsStep l.hs (c.evalHS h)

theorem ShapeCtx.plug_hs (c : ShapeCtx) (s : Shape) :
    (c.plug s).hs = c.evalHS s.hs := by
  induction c with
  | hole => rfl
  | stepL c r ih => simp [ShapeCtx.plug, Shape.hs, ShapeCtx.evalHS, ih]
  | stepR l c ih => simp [ShapeCtx.plug, Shape.hs, ShapeCtx.evalHS, ih]

theorem ShapeCtx.evalHS_mono (c : ShapeCtx) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    c.evalHS h₁ ≤ c.evalHS h₂ := by
  induction c with
  | hole => exact hle
  | stepL c r ih => exact hsStep_mono_left r.hs ih
  | stepR l c ih =>
    simp only [ShapeCtx.evalHS]
    rw [hsStep_comm l.hs, hsStep_comm l.hs]
    exact hsStep_mono_left l.hs ih

def ShapeCtx.allSidesLt (c : ShapeCtx) (h : Nat) : Prop :=
  match c with
  | .hole => True
  | .stepL c' r => r.hs < h ∧ c'.allSidesLt h
  | .stepR l c' => l.hs < h ∧ c'.allSidesLt h

theorem ShapeCtx.evalHS_le_of_allSidesLt (c : ShapeCtx) {h x : Nat}
    (hx : x ≤ h) (hs : c.allSidesLt h) : c.evalHS x ≤ h := by
  induction c with
  | hole => exact hx
  | stepL c' r ih =>
    rcases hs with ⟨hr, hc'⟩
    have hprev := ih hc'
    simp only [ShapeCtx.evalHS]
    have hstep := hsStep_le_max_succ (c'.evalHS x) r.hs
    omega
  | stepR l c' ih =>
    rcases hs with ⟨hl, hc'⟩
    have hprev := ih hc'
    simp only [ShapeCtx.evalHS]
    rw [hsStep_comm]
    have hstep := hsStep_le_max_succ (c'.evalHS x) l.hs
    omega

-- Labeled single-hole tree context
inductive TreeCtx (α : Type) where
  | hole : TreeCtx α
  | stepL (x : α) (ctx : TreeCtx α) (rightSide : Tree α) : TreeCtx α
  | stepR (x : α) (leftSide : Tree α) (ctx : TreeCtx α) : TreeCtx α

def TreeCtx.shape {α : Type} : TreeCtx α → ShapeCtx
  | .hole => .hole
  | .stepL _ c r => .stepL c.shape r.shape
  | .stepR _ l c => .stepR l.shape c.shape

def TreeCtx.plug {α : Type} : TreeCtx α → Tree α → Tree α
  | .hole, t => t
  | .stepL x c r, t => .node x (c.plug t) r
  | .stepR x l c, t => .node x l (c.plug t)

theorem TreeCtx.plug_shape {α : Type} (c : TreeCtx α) (t : Tree α) :
    (c.plug t).shape = c.shape.plug t.shape := by
  induction c with
  | hole => rfl
  | stepL _ c r ih => simp [TreeCtx.plug, Tree.shape, TreeCtx.shape, ShapeCtx.plug, ih]
  | stepR _ l c ih => simp [TreeCtx.plug, Tree.shape, TreeCtx.shape, ShapeCtx.plug, ih]

def TreeCtx.repeatPlug {α : Type} (c : TreeCtx α) : Nat → Tree α → Tree α
  | 0, t => t
  | m + 1, t => c.plug (c.repeatPlug m t)

def ShapeCtx.repeatPlug (c : ShapeCtx) : Nat → Shape → Shape
  | 0, s => s
  | m + 1, s => c.plug (c.repeatPlug m s)

theorem TreeCtx.repeatPlug_shape {α : Type} (c : TreeCtx α) (m : Nat) (t : Tree α) :
    (c.repeatPlug m t).shape = c.shape.repeatPlug m t.shape := by
  induction m with
  | zero => rfl
  | succ m ih => simp [TreeCtx.repeatPlug, ShapeCtx.repeatPlug, TreeCtx.plug_shape, ih]

theorem ShapeCtx.repeatPlug_size (c : ShapeCtx) (m : Nat) (s : Shape) :
    (c.repeatPlug m s).size = s.size + m * c.addedSize := by
  induction m with
  | zero => simp [ShapeCtx.repeatPlug]
  | succ m ih =>
    simp only [ShapeCtx.repeatPlug, ShapeCtx.plug_size, ih, Nat.succ_mul]
    omega

theorem ShapeCtx.repeatPlug_hs_le (c : ShapeCtx) {h : Nat} (m : Nat) (s : Shape)
    (hs : s.hs ≤ h) (hc : c.allSidesLt h) :
    (c.repeatPlug m s).hs ≤ h := by
  induction m with
  | zero => exact hs
  | succ m ih =>
    rw [ShapeCtx.repeatPlug, ShapeCtx.plug_hs]
    exact ShapeCtx.evalHS_le_of_allSidesLt c ih hc

/-! ## General total deterministic tree automaton with arbitrary query alphabet -/

structure MTreeAut (Q Sym QSym Out : Type) where
  blank : QSym
  decQ : DecidableEq QSym
  leaf : Sym → QSym → Q
  step : Q → Q → Sym → QSym → Q
  out : Q → Out

def isMark {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) (y : QSym) : Nat :=
  letI := A.decQ
  if y = A.blank then 0 else 1

def treeMarks {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) : Tree QSym → Nat
  | .leaf y => isMark A y
  | .node y l r => isMark A y + treeMarks A l + treeMarks A r

def ctxMarks {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) : TreeCtx QSym → Nat
  | .hole => 0
  | .stepL y c r => isMark A y + ctxMarks A c + treeMarks A r
  | .stepR y l c => isMark A y + treeMarks A l + ctxMarks A c

theorem treeMarks_plug {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    (c : TreeCtx QSym) (t : Tree QSym) :
    treeMarks A (c.plug t) = ctxMarks A c + treeMarks A t := by
  induction c with
  | hole => simp [TreeCtx.plug, ctxMarks]
  | stepL y c r ih => simp only [TreeCtx.plug, treeMarks, ctxMarks, ih]; omega
  | stepR y l c ih => simp only [TreeCtx.plug, treeMarks, ctxMarks, ih]; omega

def blankTree {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) : Shape → Tree QSym
  | .leaf => .leaf A.blank
  | .node l r => .node A.blank (blankTree A l) (blankTree A r)

def blankCtx {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) : ShapeCtx → TreeCtx QSym
  | .hole => .hole
  | .stepL c r => .stepL A.blank (blankCtx A c) (blankTree A r)
  | .stepR l c => .stepR A.blank (blankTree A l) (blankCtx A c)

theorem blankTree_shape {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) (s : Shape) :
    (blankTree A s).shape = s := by
  induction s with
  | leaf => rfl
  | node l r ihl ihr => simp [blankTree, Tree.shape, ihl, ihr]

theorem blankCtx_shape {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) (c : ShapeCtx) :
    (blankCtx A c).shape = c := by
  induction c with
  | hole => rfl
  | stepL c r ih => simp [blankCtx, TreeCtx.shape, ih, blankTree_shape]
  | stepR l c ih => simp [blankCtx, TreeCtx.shape, ih, blankTree_shape]

theorem blankTree_marks {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) (s : Shape) :
    treeMarks A (blankTree A s) = 0 := by
  letI := A.decQ
  induction s with
  | leaf => simp [blankTree, treeMarks, isMark]
  | node l r ihl ihr => simp [blankTree, treeMarks, isMark, ihl, ihr]

theorem blankCtx_marks {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) (c : ShapeCtx) :
    ctxMarks A (blankCtx A c) = 0 := by
  letI := A.decQ
  induction c with
  | hole => rfl
  | stepL c r ih => simp [blankCtx, ctxMarks, isMark, ih, blankTree_marks]
  | stepR l c ih => simp [blankCtx, ctxMarks, isMark, ih, blankTree_marks]

-- Joint evaluation on same-shape history tree and query tree (falls back to blank if mismatched)
def evalJoint {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) :
    Tree Sym → Tree QSym → Q
  | .leaf x, .leaf y => A.leaf x y
  | .node x l₁ r₁, .node y l₂ r₂ => A.step (evalJoint A l₁ l₂) (evalJoint A r₁ r₂) x y
  | .leaf x, _ => A.leaf x A.blank
  | .node x l₁ r₁, _ => A.step (evalJoint A l₁ (blankTree A l₁.shape))
                               (evalJoint A r₁ (blankTree A r₁.shape)) x A.blank

def evalBlank {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) : Tree Sym → Q
  | .leaf x => A.leaf x A.blank
  | .node x l r => A.step (evalBlank A l) (evalBlank A r) x A.blank

theorem evalJoint_blankTree {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) (t : Tree Sym) :
    evalJoint A t (blankTree A t.shape) = evalBlank A t := by
  induction t with
  | leaf x => rfl
  | node x l r ihl ihr => simp [Tree.shape, blankTree, evalJoint, evalBlank, ihl, ihr]

-- Context evaluation (taking an input state q at the hole!)
def evalCtxJoint {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) :
    TreeCtx Sym → TreeCtx QSym → Q → Q
  | .hole, .hole, q => q
  | .stepL x c r, .stepL y cq rq, q => A.step (evalCtxJoint A c cq q) (evalJoint A r rq) x y
  | .stepR x l c, .stepR y lq cq, q => A.step (evalJoint A l lq) (evalCtxJoint A c cq q) x y
  | _, _, q => q

def evalCtxBlank {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) :
    TreeCtx Sym → Q → Q
  | .hole, q => q
  | .stepL x c r, q => A.step (evalCtxBlank A c q) (evalBlank A r) x A.blank
  | .stepR x l c, q => A.step (evalBlank A l) (evalCtxBlank A c q) x A.blank

theorem evalCtxJoint_blankCtx {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    (c : TreeCtx Sym) (q : Q) :
    evalCtxJoint A c (blankCtx A c.shape) q = evalCtxBlank A c q := by
  induction c with
  | hole => rfl
  | stepL x c r ih => simp [TreeCtx.shape, blankCtx, evalCtxJoint, evalCtxBlank, ih, evalJoint_blankTree]
  | stepR x l c ih => simp [TreeCtx.shape, blankCtx, evalCtxJoint, evalCtxBlank, ih, evalJoint_blankTree]

theorem evalJoint_plug {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    (c : TreeCtx Sym) (cq : TreeCtx QSym) (t : Tree Sym) (tq : Tree QSym)
    (hc : c.shape = cq.shape) :
    evalJoint A (c.plug t) (cq.plug tq) = evalCtxJoint A c cq (evalJoint A t tq) := by
  induction c generalizing cq with
  | hole =>
    cases cq with
    | hole => rfl
    | stepL _ _ _ => simp [TreeCtx.shape] at hc
    | stepR _ _ _ => simp [TreeCtx.shape] at hc
  | stepL x c r ih =>
    cases cq with
    | hole => simp [TreeCtx.shape] at hc
    | stepR _ _ _ => simp [TreeCtx.shape] at hc
    | stepL y cq' rq =>
      simp only [TreeCtx.shape, ShapeCtx.stepL.injEq] at hc
      simp only [TreeCtx.plug, evalJoint, evalCtxJoint, ih cq' hc.1]
  | stepR x l c ih =>
    cases cq with
    | hole => simp [TreeCtx.shape] at hc
    | stepL _ _ _ => simp [TreeCtx.shape] at hc
    | stepR y lq cq' =>
      simp only [TreeCtx.shape, ShapeCtx.stepR.injEq] at hc
      simp only [TreeCtx.plug, evalJoint, evalCtxJoint, ih cq' hc.2]

theorem evalBlank_plug {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    (c : TreeCtx Sym) (t : Tree Sym) :
    evalBlank A (c.plug t) = evalCtxBlank A c (evalBlank A t) := by
  have h := evalJoint_plug A c (blankCtx A c.shape) t (blankTree A t.shape) (blankCtx_shape A c.shape).symm
  rw [← evalJoint_blankTree A (c.plug t)]
  have hbt : blankTree A (c.plug t).shape = (blankCtx A c.shape).plug (blankTree A t.shape) := by
    clear h
    induction c with
    | hole => rfl
    | stepL _ c' r ih => simp [TreeCtx.plug, Tree.shape, blankTree, TreeCtx.shape, blankCtx, ih]
    | stepR _ l c' ih => simp [TreeCtx.plug, Tree.shape, blankTree, TreeCtx.shape, blankCtx, ih]
  rw [hbt, h, evalCtxJoint_blankCtx, evalJoint_blankTree]

theorem evalJoint_repeatBlank {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    (c : TreeCtx Sym) (m : Nat) (t : Tree Sym) (tq : Tree QSym) (q : Q)
    (hfix : evalCtxBlank A c q = q) (hinit : evalJoint A t tq = q) :
    evalJoint A (c.repeatPlug m t) ((blankCtx A c.shape).repeatPlug m tq) = q := by
  induction m with
  | zero => exact hinit
  | succ m ih =>
    simp only [TreeCtx.repeatPlug]
    rw [evalJoint_plug A c (blankCtx A c.shape) _ _ (blankCtx_shape A c.shape).symm]
    rw [ih, evalCtxJoint_blankCtx, hfix]

/-! ## Part 1: Exactness of HS-stratified G5Layer (3 histories + 1 common query) -/

inductive G5Layer {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) :
    Nat → Nat → Q → Q → Q → Q → Q → Prop where
  | leaf (x₀ xV x₁ : Sym) (y : QSym) :
      G5Layer A 0 (isMark A y)
        (A.leaf x₀ A.blank) (A.leaf x₀ y)
        (A.leaf xV A.blank) (A.leaf xV y)
        (A.leaf x₁ A.blank)
  | lift {h c b0 z0 bV zV b1} :
      G5Layer A h c b0 z0 bV zV b1 →
      G5Layer A (h + 1) c b0 z0 bV zV b1
  | stepL {h c₁ c₂ l0 lz0 lV lzV l1 r0 rz0 rV rzV r1} (x₀ xV x₁ : Sym) (y : QSym) :
      G5Layer A (h + 1) c₁ l0 lz0 lV lzV l1 →
      G5Layer A h c₂ r0 rz0 rV rzV r1 →
      G5Layer A (h + 1) (isMark A y + c₁ + c₂)
        (A.step l0 r0 x₀ A.blank) (A.step lz0 rz0 x₀ y)
        (A.step lV rV xV A.blank) (A.step lzV rzV xV y)
        (A.step l1 r1 x₁ A.blank)
  | stepR {h c₁ c₂ l0 lz0 lV lzV l1 r0 rz0 rV rzV r1} (x₀ xV x₁ : Sym) (y : QSym) :
      G5Layer A h c₁ l0 lz0 lV lzV l1 →
      G5Layer A (h + 1) c₂ r0 rz0 rV rzV r1 →
      G5Layer A (h + 1) (isMark A y + c₁ + c₂)
        (A.step l0 r0 x₀ A.blank) (A.step lz0 rz0 x₀ y)
        (A.step lV rV xV A.blank) (A.step lzV rzV xV y)
        (A.step l1 r1 x₁ A.blank)

def G5Realizable {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    (h c : Nat) (b0 z0 bV zV b1 : Q) : Prop :=
  ∃ (t₀ tV t₁ : Tree Sym) (tq : Tree QSym),
    t₀.shape = tV.shape ∧ t₀.shape = t₁.shape ∧ t₀.shape = tq.shape ∧
    t₀.shape.hs ≤ h ∧ treeMarks A tq = c ∧
    evalBlank A t₀ = b0 ∧ evalJoint A t₀ tq = z0 ∧
    evalBlank A tV = bV ∧ evalJoint A tV tq = zV ∧
    evalBlank A t₁ = b1

theorem g5Layer_sound {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    {h c b0 z0 bV zV b1} (hg : G5Layer A h c b0 z0 bV zV b1) :
    G5Realizable A h c b0 z0 bV zV b1 := by
  induction hg with
  | leaf x₀ xV x₁ y =>
    exact ⟨.leaf x₀, .leaf xV, .leaf x₁, .leaf y, rfl, rfl, rfl, Nat.le_refl 0, rfl,
           rfl, rfl, rfl, rfl, rfl⟩
  | lift _ ih =>
    rcases ih with ⟨t₀, tV, t₁, tq, s1, s2, s3, hhs, hm, e1, e2, e3, e4, e5⟩
    exact ⟨t₀, tV, t₁, tq, s1, s2, s3, by omega, hm, e1, e2, e3, e4, e5⟩
  | stepL x₀ xV x₁ y _ _ ihl ihr =>
    rename_i h _ _ _ _ _ _ _ _ _ _ _ _
    rcases ihl with ⟨l0, lV, l1, lq, ls1, ls2, ls3, lhhs, lhm, le1, le2, le3, le4, le5⟩
    rcases ihr with ⟨r0, rV, r1, rq, rs1, rs2, rs3, rhhs, rhm, re1, re2, re3, re4, re5⟩
    refine ⟨.node x₀ l0 r0, .node xV lV rV, .node x₁ l1 r1, .node y lq rq,
      by simp [Tree.shape, ls1, rs1], by simp [Tree.shape, ls2, rs2], by simp [Tree.shape, ls3, rs3],
      ?_, by simp [treeMarks, lhm, rhm],
      by simp [evalBlank, le1, re1], by simp [evalJoint, le2, re2],
      by simp [evalBlank, le3, re3], by simp [evalJoint, le4, re4],
      by simp [evalBlank, le5, re5]⟩
    simp only [Tree.shape, Shape.hs]
    have hst := hsStep_le_max_succ l0.shape.hs r0.shape.hs
    omega
  | stepR x₀ xV x₁ y _ _ ihl ihr =>
    rename_i h _ _ _ _ _ _ _ _ _ _ _ _
    rcases ihl with ⟨l0, lV, l1, lq, ls1, ls2, ls3, lhhs, lhm, le1, le2, le3, le4, le5⟩
    rcases ihr with ⟨r0, rV, r1, rq, rs1, rs2, rs3, rhhs, rhm, re1, re2, re3, re4, re5⟩
    refine ⟨.node x₀ l0 r0, .node xV lV rV, .node x₁ l1 r1, .node y lq rq,
      by simp [Tree.shape, ls1, rs1], by simp [Tree.shape, ls2, rs2], by simp [Tree.shape, ls3, rs3],
      ?_, by simp [treeMarks, lhm, rhm],
      by simp [evalBlank, le1, re1], by simp [evalJoint, le2, re2],
      by simp [evalBlank, le3, re3], by simp [evalJoint, le4, re4],
      by simp [evalBlank, le5, re5]⟩
    simp only [Tree.shape, Shape.hs]
    rw [hsStep_comm]
    have hst := hsStep_le_max_succ r0.shape.hs l0.shape.hs
    omega

theorem g5Layer_mono {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    {h₁ h₂ c b0 z0 bV zV b1} (hle : h₁ ≤ h₂)
    (hg : G5Layer A h₁ c b0 z0 bV zV b1) :
    G5Layer A h₂ c b0 z0 bV zV b1 := by
  suffices aux : ∀ d, G5Layer A (h₁ + d) c b0 z0 bV zV b1 by
    have : h₁ + (h₂ - h₁) = h₂ := by omega
    rw [← this]; exact aux (h₂ - h₁)
  intro d
  induction d with
  | zero => exact hg
  | succ d ih => exact G5Layer.lift ih

theorem g5Layer_complete {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    (t₀ tV t₁ : Tree Sym) (tq : Tree QSym)
    (s1 : t₀.shape = tV.shape) (s2 : t₀.shape = t₁.shape) (s3 : t₀.shape = tq.shape)
    (h : Nat) (hhs : t₀.shape.hs ≤ h) :
    G5Layer A h (treeMarks A tq)
      (evalBlank A t₀) (evalJoint A t₀ tq)
      (evalBlank A tV) (evalJoint A tV tq)
      (evalBlank A t₁) := by
  induction t₀ generalizing tV t₁ tq h with
  | leaf x₀ =>
    cases tV with
    | node _ _ _ => simp [Tree.shape] at s1
    | leaf xV =>
      cases t₁ with
      | node _ _ _ => simp [Tree.shape] at s2
      | leaf x₁ =>
        cases tq with
        | node _ _ _ => simp [Tree.shape] at s3
        | leaf y =>
          exact g5Layer_mono A (Nat.zero_le h) (G5Layer.leaf x₀ xV x₁ y)
  | node x₀ l0 r0 ihl ihr =>
    cases tV with
    | leaf _ => simp [Tree.shape] at s1
    | node xV lV rV =>
      cases t₁ with
      | leaf _ => simp [Tree.shape] at s2
      | node x₁ l1 r1 =>
        cases tq with
        | leaf _ => simp [Tree.shape] at s3
        | node y lq rq =>
          simp only [Tree.shape, Shape.node.injEq] at s1 s2 s3
          simp only [Tree.shape, Shape.hs, hsStep_le_iff] at hhs
          rcases hhs with ⟨hpos, hl_le, hr_le, hl_lt | hr_lt⟩
          · cases h with
            | zero => omega
            | succ h' =>
              have gl := ihl lV l1 lq s1.1 s2.1 s3.1 h' (by omega)
              have gr := ihr rV r1 rq s1.2 s2.2 s3.2 (h' + 1) hr_le
              exact G5Layer.stepR x₀ xV x₁ y gl gr
          · cases h with
            | zero => omega
            | succ h' =>
              have gl := ihl lV l1 lq s1.1 s2.1 s3.1 (h' + 1) hl_le
              have gr := ihr rV r1 rq s1.2 s2.2 s3.2 h' (by omega)
              exact G5Layer.stepL x₀ xV x₁ y gl gr

theorem g5Layer_iff_realizable {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out)
    (h c : Nat) (b0 z0 bV zV b1 : Q) :
    G5Layer A h c b0 z0 bV zV b1 ↔ G5Realizable A h c b0 z0 bV zV b1 := by
  constructor
  · exact g5Layer_sound A
  · rintro ⟨t₀, tV, t₁, tq, s1, s2, s3, hhs, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact g5Layer_complete A t₀ tV t₁ tq s1 s2 s3 h hhs

/-! ## Part 2: Split-Budget 7-Track Type 1 Sufficiency (Arbitrary d >= 1, HS <= k) -/

structure SplitType1Witness {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) (d k : Nat) where
  h : Nat
  u₀ : Q
  p₁ : Q
  t₀ : Q
  t₁ : Q
  B : Tree Sym
  qB : Tree QSym
  W₀ : TreeCtx Sym
  V : TreeCtx Sym
  W₁ : TreeCtx Sym
  z : TreeCtx QSym
  T : TreeCtx Sym
  qT : TreeCtx QSym
  -- Same shapes & non-empty middle block
  hB_sh : B.shape = qB.shape
  hW_shV : W₀.shape = V.shape
  hW_sh1 : W₀.shape = W₁.shape
  hW_shz : W₀.shape = z.shape
  hW_ne : W₀.shape ≠ .hole
  hT_sh : T.shape = qT.shape
  -- Mark budget <= d
  hBudget : treeMarks A qB + ctxMarks A z + ctxMarks A qT ≤ d
  -- HS constraints
  hB_hs : B.shape.hs ≤ h
  hW_sides : W₀.shape.allSidesLt h
  hT_hs : T.shape.evalHS h ≤ k
  -- 7-track semantics + bottom & top
  hBot : evalJoint A B qB = u₀
  hW0_u0 : evalCtxBlank A W₀ u₀ = u₀
  hW0_p1 : evalCtxBlank A W₀ p₁ = p₁
  hW0_z  : evalCtxJoint A W₀ z u₀ = p₁
  hV_z   : evalCtxJoint A V z u₀ = t₀
  hV_p1  : evalCtxBlank A V p₁ = t₁
  hW1_t0 : evalCtxBlank A W₁ t₀ = t₀
  hW1_t1 : evalCtxBlank A W₁ t₁ = t₁
  hSep   : A.out (evalCtxJoint A T qT t₀) ≠ A.out (evalCtxJoint A T qT t₁)

def type1Tree {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r : Nat) : Tree Sym :=
  w.T.plug (w.W₁.repeatPlug (m - r) (w.V.plug (w.W₀.repeatPlug r w.B)))

def type1Query {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r : Nat) : Tree QSym :=
  let bC := blankCtx A w.W₀.shape
  w.qT.plug (bC.repeatPlug (m - r) (w.z.plug (bC.repeatPlug r w.qB)))

theorem type1Tree_shape {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r : Nat) (hr : r ≤ m) :
    (type1Tree w m r).shape = w.T.shape.plug (w.W₀.shape.repeatPlug (m + 1) w.B.shape) := by
  have hrep_add : ∀ (c : ShapeCtx) (a b : Nat) (s : Shape),
      c.repeatPlug a (c.plug (c.repeatPlug b s)) = c.repeatPlug (a + 1 + b) s := by
    intro c a b s
    induction a with
    | zero =>
      have : 0 + 1 + b = b + 1 := by omega
      rw [this]; rfl
    | succ a ih =>
      simp only [ShapeCtx.repeatPlug, ih]
      have : a + 1 + 1 + b = (a + 1 + b) + 1 := by omega
      rw [this]; rfl
  simp only [type1Tree, TreeCtx.plug_shape, TreeCtx.repeatPlug_shape, ← w.hW_shV, ← w.hW_sh1]
  rw [hrep_add]
  have heq : m - r + 1 + r = m + 1 := by omega
  rw [heq]

theorem type1Tree_size {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r : Nat) (hr : r ≤ m) :
    (type1Tree w m r).shape.size =
      w.B.shape.size + w.T.shape.addedSize + (m + 1) * w.W₀.shape.addedSize ∧
    1 ≤ w.W₀.shape.addedSize := by
  rw [type1Tree_shape w m r hr, ShapeCtx.plug_size, ShapeCtx.repeatPlug_size]
  exact ⟨by omega, ShapeCtx.addedSize_pos_of_ne_hole w.hW_ne⟩

theorem type1Tree_hs_le {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r : Nat) (hr : r ≤ m) :
    (type1Tree w m r).shape.hs ≤ k := by
  rw [type1Tree_shape w m r hr, ShapeCtx.plug_hs]
  have hinner : (w.W₀.shape.repeatPlug (m + 1) w.B.shape).hs ≤ w.h :=
    ShapeCtx.repeatPlug_hs_le w.W₀.shape (m + 1) w.B.shape w.hB_hs w.hW_sides
  exact Nat.le_trans (ShapeCtx.evalHS_mono w.T.shape hinner) w.hT_hs

theorem type1Query_marks_le {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r : Nat) :
    treeMarks A (type1Query w m r) ≤ d := by
  have hrep_m : ∀ (n : Nat) (t : Tree QSym),
      treeMarks A ((blankCtx A w.W₀.shape).repeatPlug n t) = treeMarks A t := by
    intro n t
    induction n with
    | zero => rfl
    | succ n ih => simp [TreeCtx.repeatPlug, treeMarks_plug, blankCtx_marks, ih]
  simp only [type1Query, treeMarks_plug, hrep_m]
  have := w.hBudget
  omega

theorem type1_eval_diag {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r : Nat) :
    evalJoint A (type1Tree w m r) (type1Query w m r) = evalCtxJoint A w.T w.qT w.t₀ := by
  simp only [type1Tree, type1Query]
  rw [evalJoint_plug A w.T w.qT _ _ w.hT_sh]
  congr 1
  have hbot : evalJoint A (w.W₀.repeatPlug r w.B) ((blankCtx A w.W₀.shape).repeatPlug r w.qB) = w.u₀ :=
    evalJoint_repeatBlank A w.W₀ r w.B w.qB w.u₀ w.hW0_u0 w.hBot
  have hmid : evalJoint A (w.V.plug (w.W₀.repeatPlug r w.B))
      (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug r w.qB)) = w.t₀ := by
    rw [evalJoint_plug A w.V w.z _ _ (w.hW_shV.symm.trans w.hW_shz), hbot, w.hV_z]
  have hW1_b : blankCtx A w.W₀.shape = blankCtx A w.W₁.shape := by rw [w.hW_sh1]
  rw [hW1_b] at hmid ⊢
  exact evalJoint_repeatBlank A w.W₁ (m - r) _ _ w.t₀ w.hW1_t0 hmid

-- Helper: split repeatPlug (a + 1 + b) into repeatPlug a (plug (repeatPlug b))
private theorem repeatPlug_split {α : Type} (c : TreeCtx α) (a b : Nat) (t : Tree α) :
    c.repeatPlug (a + 1 + b) t = c.repeatPlug a (c.plug (c.repeatPlug b t)) := by
  induction a with
  | zero =>
    have : 0 + 1 + b = b + 1 := by omega
    rw [this]; rfl
  | succ a ih =>
    have heq : a + 1 + 1 + b = (a + 1 + b) + 1 := by omega
    rw [heq, TreeCtx.repeatPlug, ih]; rfl

theorem type1_eval_above {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r₁ r₂ : Nat) (hlt : r₁ < r₂) (hr₂ : r₂ ≤ m) :
    evalJoint A (type1Tree w m r₂) (type1Query w m r₁) = evalCtxJoint A w.T w.qT w.t₁ := by
  simp only [type1Tree, type1Query]
  rw [evalJoint_plug A w.T w.qT _ _ w.hT_sh]
  congr 1
  let gap := r₂ - r₁ - 1
  have hr2_eq : r₂ = gap + 1 + r₁ := by omega
  have hmr1_eq : m - r₁ = (m - r₂) + 1 + gap := by omega
  have hW0_sp : w.W₀.repeatPlug r₂ w.B = w.W₀.repeatPlug gap (w.W₀.plug (w.W₀.repeatPlug r₁ w.B)) := by
    rw [hr2_eq, repeatPlug_split]
  have hq_sp : (blankCtx A w.W₀.shape).repeatPlug (m - r₁) (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug r₁ w.qB)) =
      (blankCtx A w.W₀.shape).repeatPlug (m - r₂) ((blankCtx A w.W₀.shape).plug
        ((blankCtx A w.W₀.shape).repeatPlug gap (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug r₁ w.qB)))) := by
    rw [hmr1_eq, repeatPlug_split]
  rw [hW0_sp, hq_sp]
  have h1 : evalJoint A (w.W₀.repeatPlug r₁ w.B) ((blankCtx A w.W₀.shape).repeatPlug r₁ w.qB) = w.u₀ :=
    evalJoint_repeatBlank A w.W₀ r₁ w.B w.qB w.u₀ w.hW0_u0 w.hBot
  have h2 : evalJoint A (w.W₀.plug (w.W₀.repeatPlug r₁ w.B))
      (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug r₁ w.qB)) = w.p₁ := by
    rw [evalJoint_plug A w.W₀ w.z _ _ w.hW_shz, h1, w.hW0_z]
  have h3 : evalJoint A (w.W₀.repeatPlug gap (w.W₀.plug (w.W₀.repeatPlug r₁ w.B)))
      ((blankCtx A w.W₀.shape).repeatPlug gap (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug r₁ w.qB))) = w.p₁ :=
    evalJoint_repeatBlank A w.W₀ gap _ _ w.p₁ w.hW0_p1 h2
  have h4 : evalJoint A (w.V.plug (w.W₀.repeatPlug gap (w.W₀.plug (w.W₀.repeatPlug r₁ w.B))))
      ((blankCtx A w.W₀.shape).plug
        ((blankCtx A w.W₀.shape).repeatPlug gap (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug r₁ w.qB)))) = w.t₁ := by
    have hV_b : blankCtx A w.W₀.shape = blankCtx A w.V.shape := by rw [w.hW_shV]
    rw [evalJoint_plug A w.V (blankCtx A w.W₀.shape) _ _ (by rw [blankCtx_shape, w.hW_shV]),
        h3, hV_b, evalCtxJoint_blankCtx, w.hV_p1]
  have hW1_b : blankCtx A w.W₀.shape = blankCtx A w.W₁.shape := by rw [w.hW_sh1]
  rw [hW1_b] at h4 ⊢
  exact evalJoint_repeatBlank A w.W₁ (m - r₂) _ _ w.t₁ w.hW1_t1 h4

-- Main theorem (T5.2 & T5.9 sufficiency): m + 1 pairwise distinct d-mark answer tables!
theorem type1_split_pairwise_distinct {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType1Witness A d k) (m r₁ r₂ : Nat)
    (h1 : r₁ ≤ m) (h2 : r₂ ≤ m) (hne : r₁ ≠ r₂) :
    ∃ q : Tree QSym,
      q.shape = (type1Tree w m r₁).shape ∧
      treeMarks A q ≤ d ∧
      A.out (evalJoint A (type1Tree w m r₁) q) ≠ A.out (evalJoint A (type1Tree w m r₂) q) := by
  have hq_sh : ∀ r ≤ m, (type1Query w m r).shape = (type1Tree w m r₁).shape := by
    intro r hr
    rw [type1Tree_shape w m r₁ h1]
    have hrep_add : ∀ (c : ShapeCtx) (a b : Nat) (s : Shape),
        c.repeatPlug a (c.plug (c.repeatPlug b s)) = c.repeatPlug (a + 1 + b) s := by
      intro c a b s
      induction a with
      | zero =>
        have : 0 + 1 + b = b + 1 := by omega
        rw [this]; rfl
      | succ a ih =>
        simp only [ShapeCtx.repeatPlug, ih]
        have : a + 1 + 1 + b = (a + 1 + b) + 1 := by omega
        rw [this]; rfl
    simp only [type1Query, TreeCtx.plug_shape, TreeCtx.repeatPlug_shape, blankCtx_shape,
               ← w.hT_sh, ← w.hW_shz, ← w.hB_sh]
    rw [hrep_add]
    have heq : m - r + 1 + r = m + 1 := by omega
    rw [heq]
  by_cases hlt : r₁ < r₂
  · refine ⟨type1Query w m r₁, hq_sh r₁ h1, type1Query_marks_le w m r₁, ?_⟩
    rw [type1_eval_diag w m r₁, type1_eval_above w m r₁ r₂ hlt h2]
    exact w.hSep
  · have hgt : r₂ < r₁ := by omega
    refine ⟨type1Query w m r₂, hq_sh r₂ h2, type1Query_marks_le w m r₂, ?_⟩
    rw [type1_eval_above w m r₂ r₁ hgt h1, type1_eval_diag w m r₂]
    exact Ne.symm w.hSep

/-! ## Part 3: Split-Budget 9-Track Type 3 (GT) Sufficiency (Arbitrary d >= 1, HS <= k) -/

structure SplitType3Witness {Q Sym QSym Out : Type} (A : MTreeAut Q Sym QSym Out) (d k : Nat) where
  h : Nat
  u₀ : Q
  u₁ : Q
  p₁ : Q
  t₀ : Q
  t₁ : Q
  B : Tree Sym
  qB : Tree QSym
  W₀ : TreeCtx Sym
  V : TreeCtx Sym
  W₁ : TreeCtx Sym
  z : TreeCtx QSym
  T : TreeCtx Sym
  qT : TreeCtx QSym
  hB_sh : B.shape = qB.shape
  hW_shV : W₀.shape = V.shape
  hW_sh1 : W₀.shape = W₁.shape
  hW_shz : W₀.shape = z.shape
  hW_ne : W₀.shape ≠ .hole
  hT_sh : T.shape = qT.shape
  hBudget : treeMarks A qB + ctxMarks A z + ctxMarks A qT ≤ d
  hB_hs : B.shape.hs ≤ h
  hW_sides : W₀.shape.allSidesLt h
  hT_hs : T.shape.evalHS h ≤ k
  -- 9-track GT semantics:
  hBot   : evalJoint A B qB = u₀
  hW0_u0 : evalCtxBlank A W₀ u₀ = u₀
  hW0_p1 : evalCtxBlank A W₀ p₁ = p₁
  hW0_z  : evalCtxJoint A W₀ z u₀ = p₁
  hV_u0  : evalCtxBlank A V u₀ = u₁
  hV_p1  : evalCtxBlank A V p₁ = t₁
  hW1_u1 : evalCtxBlank A W₁ u₁ = u₁
  hW1_t0 : evalCtxBlank A W₁ t₀ = t₀
  hW1_t1 : evalCtxBlank A W₁ t₁ = t₁
  hW1_z  : evalCtxJoint A W₁ z u₁ = t₀
  hSep   : A.out (evalCtxJoint A T qT t₀) ≠ A.out (evalCtxJoint A T qT t₁)

def type3Tree {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType3Witness A d k) (m r : Nat) : Tree Sym :=
  w.T.plug (w.W₁.repeatPlug (m - r) (w.V.plug (w.W₀.repeatPlug r w.B)))

def type3Query {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType3Witness A d k) (m j : Nat) : Tree QSym :=
  let bC := blankCtx A w.W₀.shape
  w.qT.plug (bC.repeatPlug (m - j) (w.z.plug (bC.repeatPlug j w.qB)))

theorem type3_eval_below {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType3Witness A d k) (m r j : Nat) (hlt : r < j) (hj : j ≤ m) :
    evalJoint A (type3Tree w m r) (type3Query w m j) = evalCtxJoint A w.T w.qT w.t₀ := by
  simp only [type3Tree, type3Query]
  rw [evalJoint_plug A w.T w.qT _ _ w.hT_sh]
  congr 1
  -- Decompose j = (j - r - 1) + 1 + r and (m - r) = (m - j) + 1 + (j - r - 1)!
  let gap := j - r - 1
  have hj_eq : j = gap + 1 + r := by omega
  have hmr_eq : m - r = (m - j) + 1 + gap := by omega
  have hW1_sp : w.W₁.repeatPlug (m - r) (w.V.plug (w.W₀.repeatPlug r w.B)) =
      w.W₁.repeatPlug (m - j) (w.W₁.plug (w.W₁.repeatPlug gap (w.V.plug (w.W₀.repeatPlug r w.B)))) := by
    rw [hmr_eq, repeatPlug_split]
  have hq_sp : (blankCtx A w.W₀.shape).repeatPlug j w.qB =
      (blankCtx A w.W₀.shape).repeatPlug gap ((blankCtx A w.W₀.shape).plug ((blankCtx A w.W₀.shape).repeatPlug r w.qB)) := by
    rw [hj_eq, repeatPlug_split]
  rw [hW1_sp, hq_sp]
  have h1 : evalJoint A (w.W₀.repeatPlug r w.B) ((blankCtx A w.W₀.shape).repeatPlug r w.qB) = w.u₀ :=
    evalJoint_repeatBlank A w.W₀ r w.B w.qB w.u₀ w.hW0_u0 w.hBot
  have h2 : evalJoint A (w.V.plug (w.W₀.repeatPlug r w.B))
      ((blankCtx A w.W₀.shape).plug ((blankCtx A w.W₀.shape).repeatPlug r w.qB)) = w.u₁ := by
    have hV_b : blankCtx A w.W₀.shape = blankCtx A w.V.shape := by rw [w.hW_shV]
    rw [evalJoint_plug A w.V (blankCtx A w.W₀.shape) _ _ (by rw [blankCtx_shape, w.hW_shV]),
        h1, hV_b, evalCtxJoint_blankCtx, w.hV_u0]
  have hW1_b : blankCtx A w.W₀.shape = blankCtx A w.W₁.shape := by rw [w.hW_sh1]
  have h3 : evalJoint A (w.W₁.repeatPlug gap (w.V.plug (w.W₀.repeatPlug r w.B)))
      ((blankCtx A w.W₀.shape).repeatPlug gap
        ((blankCtx A w.W₀.shape).plug ((blankCtx A w.W₀.shape).repeatPlug r w.qB))) = w.u₁ := by
    rw [hW1_b] at h2 ⊢
    exact evalJoint_repeatBlank A w.W₁ gap _ _ w.u₁ w.hW1_u1 h2
  have h4 : evalJoint A (w.W₁.plug (w.W₁.repeatPlug gap (w.V.plug (w.W₀.repeatPlug r w.B))))
      (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug gap
        ((blankCtx A w.W₀.shape).plug ((blankCtx A w.W₀.shape).repeatPlug r w.qB)))) = w.t₀ := by
    rw [evalJoint_plug A w.W₁ w.z _ _ (w.hW_sh1.symm.trans w.hW_shz), h3, w.hW1_z]
  rw [hW1_b] at h4 ⊢
  exact evalJoint_repeatBlank A w.W₁ (m - j) _ _ w.t₀ w.hW1_t0 h4

theorem type3_eval_above {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType3Witness A d k) (m r j : Nat) (hlt : j < r) (hr : r ≤ m) :
    evalJoint A (type3Tree w m r) (type3Query w m j) = evalCtxJoint A w.T w.qT w.t₁ := by
  simp only [type3Tree, type3Query]
  rw [evalJoint_plug A w.T w.qT _ _ w.hT_sh]
  congr 1
  let gap := r - j - 1
  have hr_eq : r = gap + 1 + j := by omega
  have hmj_eq : m - j = (m - r) + 1 + gap := by omega
  have hW0_sp : w.W₀.repeatPlug r w.B = w.W₀.repeatPlug gap (w.W₀.plug (w.W₀.repeatPlug j w.B)) := by
    rw [hr_eq, repeatPlug_split]
  have hq_sp : (blankCtx A w.W₀.shape).repeatPlug (m - j) (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug j w.qB)) =
      (blankCtx A w.W₀.shape).repeatPlug (m - r) ((blankCtx A w.W₀.shape).plug
        ((blankCtx A w.W₀.shape).repeatPlug gap (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug j w.qB)))) := by
    rw [hmj_eq, repeatPlug_split]
  rw [hW0_sp, hq_sp]
  have h1 : evalJoint A (w.W₀.repeatPlug j w.B) ((blankCtx A w.W₀.shape).repeatPlug j w.qB) = w.u₀ :=
    evalJoint_repeatBlank A w.W₀ j w.B w.qB w.u₀ w.hW0_u0 w.hBot
  have h2 : evalJoint A (w.W₀.plug (w.W₀.repeatPlug j w.B))
      (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug j w.qB)) = w.p₁ := by
    rw [evalJoint_plug A w.W₀ w.z _ _ w.hW_shz, h1, w.hW0_z]
  have h3 : evalJoint A (w.W₀.repeatPlug gap (w.W₀.plug (w.W₀.repeatPlug j w.B)))
      ((blankCtx A w.W₀.shape).repeatPlug gap (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug j w.qB))) = w.p₁ :=
    evalJoint_repeatBlank A w.W₀ gap _ _ w.p₁ w.hW0_p1 h2
  have h4 : evalJoint A (w.V.plug (w.W₀.repeatPlug gap (w.W₀.plug (w.W₀.repeatPlug j w.B))))
      ((blankCtx A w.W₀.shape).plug
        ((blankCtx A w.W₀.shape).repeatPlug gap (w.z.plug ((blankCtx A w.W₀.shape).repeatPlug j w.qB)))) = w.t₁ := by
    have hV_b : blankCtx A w.W₀.shape = blankCtx A w.V.shape := by rw [w.hW_shV]
    rw [evalJoint_plug A w.V (blankCtx A w.W₀.shape) _ _ (by rw [blankCtx_shape, w.hW_shV]),
        h3, hV_b, evalCtxJoint_blankCtx, w.hV_p1]
  have hW1_b : blankCtx A w.W₀.shape = blankCtx A w.W₁.shape := by rw [w.hW_sh1]
  rw [hW1_b] at h4 ⊢
  exact evalJoint_repeatBlank A w.W₁ (m - r) _ _ w.t₁ w.hW1_t1 h4

-- Exact lower-triangular GT matrix on even history indices 2*a and odd query indices 2*b + 1!
theorem type3_exact_gt_matrix {Q Sym QSym Out : Type} {A : MTreeAut Q Sym QSym Out} {d k : Nat}
    (w : SplitType3Witness A d k) (N a b : Nat) (ha : a ≤ N) (hb : b < N) :
    A.out (evalJoint A (type3Tree w (2 * N) (2 * a)) (type3Query w (2 * N) (2 * b + 1))) =
      if a ≤ b then A.out (evalCtxJoint A w.T w.qT w.t₀)
      else A.out (evalCtxJoint A w.T w.qT w.t₁) := by
  by_cases hle : a ≤ b
  · simp only [hle, ite_true]
    rw [type3_eval_below w (2 * N) (2 * a) (2 * b + 1) (by omega) (by omega)]
  · simp only [hle, ite_false]
    rw [type3_eval_above w (2 * N) (2 * a) (2 * b + 1) (by omega) (by omega)]

/-! ## Axiom audit -/
#print axioms g5Layer_iff_realizable
#print axioms type1Tree_shape
#print axioms type1Tree_size
#print axioms type1Tree_hs_le
#print axioms type1Query_marks_le
#print axioms type1_split_pairwise_distinct
#print axioms type3_exact_gt_matrix

end Type1TreeIDA
