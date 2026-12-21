import Std
/- No mathlib. Standalone formalization for R9 Phase 2:
   - Binary trees, skeletons, same-shape relation, and bottom-up evaluation.
   - Equivalence of semantic R_pair with its inductive least fixed point, and
     Q_reach with diag(R_pair).
   - Reverse-direction collapse: given R_pair, R_mark is 4-track single-path
     reachability and Q_sep is 2-track backward reachability.
   - Theorem 2 core lemmas: reset-to-0 greedy cluster marking bound, reset-to-1
     counterexample (k=3, N=7), and the exact active cluster path inequality. -/
namespace TreePair
set_option maxHeartbeats 2000000

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

def Shape.size : Shape → Nat
  | .leaf => 1
  | .node l r => 1 + l.size + r.size

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def SameShape {α β : Type} (t₁ : Tree α) (t₂ : Tree β) : Prop :=
  t₁.shape = t₂.shape

theorem sameShape_refl {α : Type} (t : Tree α) : SameShape t t := rfl

theorem sameShape_symm {α β : Type} {t₁ : Tree α} {t₂ : Tree β}
    (h : SameShape t₁ t₂) : SameShape t₂ t₁ := h.symm

theorem sameShape_trans {α β γ : Type} {t₁ : Tree α} {t₂ : Tree β} {t₃ : Tree γ}
    (h₁ : SameShape t₁ t₂) (h₂ : SameShape t₂ t₃) : SameShape t₁ t₃ := h₁.trans h₂

inductive Path where
  | here : Path
  | left : Path → Path
  | right : Path → Path
  deriving DecidableEq

def ValidPos : Shape → Path → Prop
  | _, .here => True
  | .leaf, .left _ => False
  | .leaf, .right _ => False
  | .node l _, .left p => ValidPos l p
  | .node _ r, .right p => ValidPos r p

structure TreeAut (Q Sym : Type) where
  leafU : Sym → Q
  leafM : Sym → Q
  intU : Q → Q → Sym → Q
  intM : Q → Q → Sym → Q
  out : Q → Bool

section Eval
variable {Q Sym : Type}

def evalU (A : TreeAut Q Sym) : Tree Sym → Q
  | .leaf x => A.leafU x
  | .node x l r => A.intU (evalU A l) (evalU A r) x

def evalM (A : TreeAut Q Sym) : Tree Sym → Path → Q
  | .leaf x, .here => A.leafM x
  | .leaf x, .left _ => A.leafU x
  | .leaf x, .right _ => A.leafU x
  | .node x l r, .here => A.intM (evalU A l) (evalU A r) x
  | .node x l r, .left p => A.intU (evalM A l p) (evalU A r) x
  | .node x l r, .right p => A.intU (evalU A l) (evalM A r p) x

def RPair (A : TreeAut Q Sym) (p q : Q) : Prop :=
  ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ evalU A t₁ = p ∧ evalU A t₂ = q

inductive RPairLFP (A : TreeAut Q Sym) : Q → Q → Prop where
  | leaf (x₁ x₂ : Sym) : RPairLFP A (A.leafU x₁) (A.leafU x₂)
  | node {l₁ l₂ r₁ r₂ : Q} :
      RPairLFP A l₁ l₂ → RPairLFP A r₁ r₂ → (x₁ x₂ : Sym) →
      RPairLFP A (A.intU l₁ r₁ x₁) (A.intU l₂ r₂ x₂)

theorem rpair_iff_lfp (A : TreeAut Q Sym) (p q : Q) :
    RPair A p q ↔ RPairLFP A p q := by
  constructor
  · rintro ⟨t₁, t₂, hs, h₁, h₂⟩
    induction t₁ generalizing t₂ p q with
    | leaf x₁ =>
      cases t₂ with
      | leaf x₂ =>
        simp only [evalU] at h₁ h₂
        subst h₁; subst h₂
        exact RPairLFP.leaf x₁ x₂
      | node _ _ _ => simp [SameShape, Tree.shape] at hs
    | node x₁ l₁ r₁ ihl ihr =>
      cases t₂ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node x₂ l₂ r₂ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        simp only [evalU] at h₁ h₂
        subst h₁; subst h₂
        exact RPairLFP.node (ihl _ _ l₂ hs.1 rfl rfl) (ihr _ _ r₂ hs.2 rfl rfl) x₁ x₂
  · intro h
    induction h with
    | leaf x₁ x₂ =>
      exact ⟨.leaf x₁, .leaf x₂, rfl, rfl, rfl⟩
    | node _ _ x₁ x₂ ihl ihr =>
      obtain ⟨l₁, l₂, hsl, hl₁, hl₂⟩ := ihl
      obtain ⟨r₁, r₂, hsr, hr₁, hr₂⟩ := ihr
      unfold SameShape at hsl hsr
      exact ⟨.node x₁ l₁ r₁, .node x₂ l₂ r₂, by simp [SameShape, Tree.shape, hsl, hsr],
        by simp [evalU, hl₁, hr₁], by simp [evalU, hl₂, hr₂]⟩

def QReach (A : TreeAut Q Sym) (q : Q) : Prop :=
  ∃ t : Tree Sym, evalU A t = q

theorem qreach_iff_rpair_diag (A : TreeAut Q Sym) (q : Q) :
    QReach A q ↔ RPair A q q := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, t, rfl, ht, ht⟩
  · rintro ⟨t₁, _, _, ht₁, _⟩
    exact ⟨t₁, ht₁⟩

def RMark (A : TreeAut Q Sym) (r₀ r₁ m₀ m₁ : Q) : Prop :=
  ∃ t₀ t₁ p, SameShape t₀ t₁ ∧ ValidPos t₀.shape p ∧
    evalU A t₀ = r₀ ∧ evalU A t₁ = r₁ ∧
    evalM A t₀ p = m₀ ∧ evalM A t₁ p = m₁

inductive RMarkPath4 (A : TreeAut Q Sym) : Q → Q → Q → Q → Prop where
  | baseLeaf (x₀ x₁ : Sym) :
      RMarkPath4 A (A.leafU x₀) (A.leafU x₁) (A.leafM x₀) (A.leafM x₁)
  | baseInt {l₀ l₁ w₀ w₁ : Q} :
      RPair A l₀ l₁ → RPair A w₀ w₁ → (x₀ x₁ : Sym) →
      RMarkPath4 A (A.intU l₀ w₀ x₀) (A.intU l₁ w₁ x₁)
                   (A.intM l₀ w₀ x₀) (A.intM l₁ w₁ x₁)
  | stepLeft {u₀ u₁ m₀ m₁ w₀ w₁ : Q} :
      RMarkPath4 A u₀ u₁ m₀ m₁ → RPair A w₀ w₁ → (x₀ x₁ : Sym) →
      RMarkPath4 A (A.intU u₀ w₀ x₀) (A.intU u₁ w₁ x₁)
                   (A.intU m₀ w₀ x₀) (A.intU m₁ w₁ x₁)
  | stepRight {w₀ w₁ u₀ u₁ m₀ m₁ : Q} :
      RPair A w₀ w₁ → RMarkPath4 A u₀ u₁ m₀ m₁ → (x₀ x₁ : Sym) →
      RMarkPath4 A (A.intU w₀ u₀ x₀) (A.intU w₁ u₁ x₁)
                   (A.intU w₀ m₀ x₀) (A.intU w₁ m₁ x₁)

theorem rmark_iff_path4 (A : TreeAut Q Sym) (r₀ r₁ m₀ m₁ : Q) :
    RMark A r₀ r₁ m₀ m₁ ↔ RMarkPath4 A r₀ r₁ m₀ m₁ := by
  constructor
  · rintro ⟨t₀, t₁, p, hs, hv, hu₀, hu₁, hm₀, hm₁⟩
    induction t₀ generalizing t₁ p r₀ r₁ m₀ m₁ with
    | leaf x₀ =>
      cases t₁ with
      | leaf x₁ =>
        cases p with
        | here =>
          simp only [evalU, evalM] at hu₀ hu₁ hm₀ hm₁
          subst hu₀; subst hu₁; subst hm₀; subst hm₁
          exact RMarkPath4.baseLeaf x₀ x₁
        | left _ => simp [Tree.shape, ValidPos] at hv
        | right _ => simp [Tree.shape, ValidPos] at hv
      | node _ _ _ => simp [SameShape, Tree.shape] at hs
    | node x₀ l₀ w₀ ihl ihw =>
      cases t₁ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node x₁ l₁ w₁ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        cases p with
        | here =>
          simp only [evalU, evalM] at hu₀ hu₁ hm₀ hm₁
          subst hu₀; subst hu₁; subst hm₀; subst hm₁
          exact RMarkPath4.baseInt
            ⟨l₀, l₁, hs.1, rfl, rfl⟩
            ⟨w₀, w₁, hs.2, rfl, rfl⟩ x₀ x₁
        | left p' =>
          simp only [Tree.shape, ValidPos] at hv
          simp only [evalU, evalM] at hu₀ hu₁ hm₀ hm₁
          subst hu₀; subst hu₁; subst hm₀; subst hm₁
          exact RMarkPath4.stepLeft
            (ihl _ _ _ _ l₁ p' hs.1 hv rfl rfl rfl rfl)
            ⟨w₀, w₁, hs.2, rfl, rfl⟩ x₀ x₁
        | right p' =>
          simp only [Tree.shape, ValidPos] at hv
          simp only [evalU, evalM] at hu₀ hu₁ hm₀ hm₁
          subst hu₀; subst hu₁; subst hm₀; subst hm₁
          exact RMarkPath4.stepRight
            ⟨l₀, l₁, hs.1, rfl, rfl⟩
            (ihw _ _ _ _ w₁ p' hs.2 hv rfl rfl rfl rfl) x₀ x₁
  · intro h
    induction h with
    | baseLeaf x₀ x₁ =>
      exact ⟨.leaf x₀, .leaf x₁, .here, rfl, trivial, rfl, rfl, rfl, rfl⟩
    | baseInt hl hw x₀ x₁ =>
      obtain ⟨l₀, l₁, hsl, huL₀, huL₁⟩ := hl
      obtain ⟨w₀, w₁, hsw, huW₀, huW₁⟩ := hw
      unfold SameShape at hsl hsw
      exact ⟨.node x₀ l₀ w₀, .node x₁ l₁ w₁, .here,
        by simp [SameShape, Tree.shape, hsl, hsw], trivial,
        by simp [evalU, huL₀, huW₀], by simp [evalU, huL₁, huW₁],
        by simp [evalM, huL₀, huW₀], by simp [evalM, huL₁, huW₁]⟩
    | stepLeft _ hw x₀ x₁ ih =>
      obtain ⟨u₀, u₁, p', hsu, hvu, hu₀, hu₁, hm₀, hm₁⟩ := ih
      obtain ⟨w₀, w₁, hsw, hw₀, hw₁⟩ := hw
      unfold SameShape at hsu hsw
      exact ⟨.node x₀ u₀ w₀, .node x₁ u₁ w₁, .left p',
        by simp [SameShape, Tree.shape, hsu, hsw], by simp [Tree.shape, ValidPos, hvu],
        by simp [evalU, hu₀, hw₀], by simp [evalU, hu₁, hw₁],
        by simp [evalM, hm₀, hw₀], by simp [evalM, hm₁, hw₁]⟩
    | stepRight hw _ x₀ x₁ ih =>
      obtain ⟨w₀, w₁, hsw, hw₀, hw₁⟩ := hw
      obtain ⟨u₀, u₁, p', hsu, hvu, hu₀, hu₁, hm₀, hm₁⟩ := ih
      unfold SameShape at hsw hsu
      exact ⟨.node x₀ w₀ u₀, .node x₁ w₁ u₁, .right p',
        by simp [SameShape, Tree.shape, hsw, hsu], by simp [Tree.shape, ValidPos, hvu],
        by simp [evalU, hw₀, hu₀], by simp [evalU, hw₁, hu₁],
        by simp [evalM, hw₀, hm₀], by simp [evalM, hw₁, hm₁]⟩

inductive Ctx (Sym : Type) where
  | hole : Ctx Sym
  | stepL (x : Sym) (r : Tree Sym) (outer : Ctx Sym) : Ctx Sym
  | stepR (x : Sym) (l : Tree Sym) (outer : Ctx Sym) : Ctx Sym

def evalCtx (A : TreeAut Q Sym) : Ctx Sym → Q → Q
  | .hole, q => q
  | .stepL x r outer, q => evalCtx A outer (A.intU q (evalU A r) x)
  | .stepR x l outer, q => evalCtx A outer (A.intU (evalU A l) q x)

def QSep (A : TreeAut Q Sym) (t₀ t₁ : Q) : Prop :=
  ∃ c : Ctx Sym, A.out (evalCtx A c t₀) ≠ A.out (evalCtx A c t₁)

inductive QSepPath2 (A : TreeAut Q Sym) : Q → Q → Prop where
  | diff {u₀ u₁ : Q} : A.out u₀ ≠ A.out u₁ → QSepPath2 A u₀ u₁
  | stepLeft {u₀ u₁ r : Q} :
      RPair A r r → (x : Sym) →
      QSepPath2 A (A.intU u₀ r x) (A.intU u₁ r x) →
      QSepPath2 A u₀ u₁
  | stepRight {u₀ u₁ l : Q} :
      RPair A l l → (x : Sym) →
      QSepPath2 A (A.intU l u₀ x) (A.intU l u₁ x) →
      QSepPath2 A u₀ u₁

theorem qsep_iff_path2 (A : TreeAut Q Sym) (t₀ t₁ : Q) :
    QSep A t₀ t₁ ↔ QSepPath2 A t₀ t₁ := by
  constructor
  · rintro ⟨c, hc⟩
    induction c generalizing t₀ t₁ with
    | hole =>
      exact QSepPath2.diff hc
    | stepL x r outer ih =>
      simp only [evalCtx] at hc
      exact QSepPath2.stepLeft ⟨r, r, rfl, rfl, rfl⟩ x (ih _ _ hc)
    | stepR x l outer ih =>
      simp only [evalCtx] at hc
      exact QSepPath2.stepRight ⟨l, l, rfl, rfl, rfl⟩ x (ih _ _ hc)
  · intro h
    induction h with
    | diff hd =>
      exact ⟨.hole, hd⟩
    | stepLeft hr x _ ih =>
      obtain ⟨r, hrq⟩ := (qreach_iff_rpair_diag A _).mpr hr
      obtain ⟨outer, houter⟩ := ih
      exact ⟨.stepL x r outer, by simp only [evalCtx, hrq]; exact houter⟩
    | stepRight hl x _ ih =>
      obtain ⟨l, hlq⟩ := (qreach_iff_rpair_diag A _).mpr hl
      obtain ⟨outer, houter⟩ := ih
      exact ⟨.stepR x l outer, by simp only [evalCtx, hlq]; exact houter⟩

end Eval

/-! ## Theorem 2 Core Combinatorial Lemmas -/

def greedyMark0 (k : Nat) : Shape → Nat × Nat
  | .leaf => (0, 1)
  | .node l r =>
    let (ml, rl) := greedyMark0 k l
    let (mr, rr) := greedyMark0 k r
    let w := 1 + rl + rr
    if w ≥ k then (ml + mr + 1, 0) else (ml + mr, w)

theorem greedyMark0_bound (k : Nat) (hk : 2 ≤ k) (s : Shape) :
    k * (greedyMark0 k s).1 + (greedyMark0 k s).2 ≤ s.size ∧
    (greedyMark0 k s).2 < k := by
  induction s with
  | leaf =>
    simp [greedyMark0, Shape.size]
    omega
  | node l r ihl ihr =>
    unfold greedyMark0
    rcases hl : greedyMark0 k l with ⟨ml, rl⟩
    rcases hr : greedyMark0 k r with ⟨mr, rr⟩
    rw [hl] at ihl
    rw [hr] at ihr
    dsimp only at ihl ihr ⊢
    by_cases hw : 1 + rl + rr ≥ k
    · simp only [hw, ite_true, Shape.size]
      have hmul : k * (ml + mr + 1) = k * ml + k * mr + k := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      constructor <;> omega
    · simp only [hw, ite_false, Shape.size]
      have hmul : k * (ml + mr) = k * ml + k * mr := Nat.mul_add k ml mr
      constructor <;> omega

theorem greedyMark0_count (k : Nat) (hk : 2 ≤ k) (s : Shape) :
    k * (greedyMark0 k s).1 ≤ s.size := by
  have h := (greedyMark0_bound k hk s).1
  omega

def greedyMark1 (k : Nat) : Shape → Nat × Nat
  | .leaf => (0, 1)
  | .node l r =>
    let (ml, rl) := greedyMark1 k l
    let (mr, rr) := greedyMark1 k r
    let w := 1 + rl + rr
    if w ≥ k then (ml + mr + 1, 1) else (ml + mr, w)

def perfect2 : Shape :=
  .node (.node .leaf .leaf) (.node .leaf .leaf)

theorem reset1_counterexample :
    perfect2.size = 7 ∧ (greedyMark1 3 perfect2).1 = 3 ∧
    3 * (greedyMark1 3 perfect2).1 > perfect2.size := by
  decide

inductive CompTree where
  | empty : CompTree
  | node (eL eR : Bool) (l r : CompTree) : CompTree

def b2n (b : Bool) : Nat := if b then 1 else 0

def actCount : CompTree → Nat
  | .empty => 0
  | .node eL eR l r => b2n eL + b2n eR + actCount l + actCount r

def maxActiveChain : CompTree → Nat
  | .empty => 0
  | .node eL eR l r =>
    max (match l with
         | .empty => 0
         | .node a b c d =>
           if eL || eR || decide (actCount r > 0) then maxActiveChain (.node a b c d) + 1
           else maxActiveChain (.node a b c d))
        (match r with
         | .empty => 0
         | .node a b c d =>
           if eL || eR || decide (actCount l > 0) then maxActiveChain (.node a b c d) + 1
           else maxActiveChain (.node a b c d))

private theorem pow2_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem maxActiveChain_ge_left (eL eR : Bool) (l r : CompTree) (hl : actCount l > 0) :
    (if eL || eR || decide (actCount r > 0) then maxActiveChain l + 1 else maxActiveChain l) ≤
      maxActiveChain (.node eL eR l r) := by
  cases l with
  | empty => simp [actCount] at hl
  | node a b c d =>
    cases r <;> simp only [maxActiveChain] <;> exact Nat.le_max_left _ _

private theorem maxActiveChain_ge_right (eL eR : Bool) (l r : CompTree) (hr : actCount r > 0) :
    (if eL || eR || decide (actCount l > 0) then maxActiveChain r + 1 else maxActiveChain r) ≤
      maxActiveChain (.node eL eR l r) := by
  cases r with
  | empty => simp [actCount] at hr
  | node a b c d =>
    cases l <;> simp only [maxActiveChain] <;> exact Nat.le_max_right _ _

theorem active_path_bound (t : CompTree) :
    actCount t > 0 → actCount t + 2 ≤ 4 * 2 ^ (maxActiveChain t) := by
  induction t with
  | empty =>
    intro h; simp [actCount] at h
  | node eL eR l r ihl ihr =>
    intro _
    have hact : actCount (.node eL eR l r) = b2n eL + b2n eR + actCount l + actCount r := rfl
    have heB : b2n eL + b2n eR ≤ 2 := by cases eL <;> cases eR <;> decide
    have hePos : (eL || eR) = true ∨ (eL = false ∧ eR = false) := by
      cases eL <;> cases eR <;> simp
    by_cases hL : actCount l > 0
    · have ihL := ihl hL
      have hgeL := maxActiveChain_ge_left eL eR l r hL
      by_cases hR : actCount r > 0
      · have ihR := ihr hR
        have hgeR := maxActiveChain_ge_right eL eR l r hR
        have h1 : maxActiveChain l + 1 ≤ maxActiveChain (.node eL eR l r) := by
          simpa [hR] using hgeL
        have h2 : maxActiveChain r + 1 ≤ maxActiveChain (.node eL eR l r) := by
          simpa [hL] using hgeR
        let m := max (maxActiveChain l) (maxActiveChain r)
        have hpowL : 2 ^ maxActiveChain l ≤ 2 ^ m :=
          Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
        have hpowR : 2 ^ maxActiveChain r ≤ 2 ^ m :=
          Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
        have hpowM : 2 ^ (m + 1) ≤ 2 ^ maxActiveChain (.node eL eR l r) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hstep : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        omega
      · have hr0 : actCount r = 0 := by omega
        rcases hePos with he | ⟨hfL, hfR⟩
        · have h1 : maxActiveChain l + 1 ≤ maxActiveChain (.node eL eR l r) := by
            simpa [he] using hgeL
          have hpow : 4 * 2 ^ (maxActiveChain l + 1) ≤ 4 * 2 ^ maxActiveChain (.node eL eR l r) :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) h1)
          have hstep : 2 ^ (maxActiveChain l + 1) = 2 ^ maxActiveChain l * 2 :=
            Nat.pow_succ 2 (maxActiveChain l)
          have hp := pow2_pos (maxActiveChain l)
          omega
        · have h1 : maxActiveChain l ≤ maxActiveChain (.node eL eR l r) := by
            simpa [hfL, hfR, hr0] using hgeL
          have hpow : 4 * 2 ^ maxActiveChain l ≤ 4 * 2 ^ maxActiveChain (.node eL eR l r) :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) h1)
          have hb0 : b2n eL + b2n eR = 0 := by simp [hfL, hfR, b2n]
          omega
    · have hl0 : actCount l = 0 := by omega
      by_cases hR : actCount r > 0
      · have ihR := ihr hR
        have hgeR := maxActiveChain_ge_right eL eR l r hR
        rcases hePos with he | ⟨hfL, hfR⟩
        · have h1 : maxActiveChain r + 1 ≤ maxActiveChain (.node eL eR l r) := by
            simpa [he] using hgeR
          have hpow : 4 * 2 ^ (maxActiveChain r + 1) ≤ 4 * 2 ^ maxActiveChain (.node eL eR l r) :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) h1)
          have hstep : 2 ^ (maxActiveChain r + 1) = 2 ^ maxActiveChain r * 2 :=
            Nat.pow_succ 2 (maxActiveChain r)
          have hp := pow2_pos (maxActiveChain r)
          omega
        · have h1 : maxActiveChain r ≤ maxActiveChain (.node eL eR l r) := by
            simpa [hfL, hfR, hl0] using hgeR
          have hpow : 4 * 2 ^ maxActiveChain r ≤ 4 * 2 ^ maxActiveChain (.node eL eR l r) :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) h1)
          have hb0 : b2n eL + b2n eR = 0 := by simp [hfL, hfR, b2n]
          omega
      · have hr0 : actCount r = 0 := by omega
        have hp := pow2_pos (maxActiveChain (.node eL eR l r))
        omega

#print axioms rpair_iff_lfp
#print axioms qreach_iff_rpair_diag
#print axioms rmark_iff_path4
#print axioms qsep_iff_path2
#print axioms greedyMark0_bound
#print axioms greedyMark0_count
#print axioms reset1_counterexample
#print axioms active_path_bound
end TreePair
