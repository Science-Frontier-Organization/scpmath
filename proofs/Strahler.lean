import Std
/- No mathlib. Standalone formalization for R9 Phase 3:
   - Horton-Strahler number (HS) on binary tree shapes and basic bounds.
   - Single-hole contexts, HS composition, and exact repetition stabilization:
     for nonempty c and m >= 2, repeatCtxHS c m h = max h (maxSideHS c + 1).
   - Constant-HS subinterval pigeonhole lemma for monotone Nat functions.
   - HS-stratified R_pair (exact & <= k), 1D step characterization of R_{k+1}
     over R_k, exact-HS 4-track R_mark, and exact-HS 2-track Q_sep. -/
namespace Strahler
set_option maxHeartbeats 2000000

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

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

theorem hsStep_comm (a b : Nat) : hsStep a b = hsStep b a := by
  unfold hsStep
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h', Nat.max_comm]

theorem hsStep_pos (a b : Nat) : 1 ≤ hsStep a b := by
  unfold hsStep
  by_cases h : a = b <;> simp [h] <;> omega

theorem hsStep_ge_left (a b : Nat) : a ≤ hsStep a b := by
  unfold hsStep
  by_cases h : a = b <;> simp [h] <;> omega

theorem hsStep_ge_right (a b : Nat) : b ≤ hsStep a b := by
  rw [hsStep_comm]
  exact hsStep_ge_left b a

theorem hsStep_mono_left {a₁ a₂ : Nat} (b : Nat) (h : a₁ ≤ a₂) :
    hsStep a₁ b ≤ hsStep a₂ b := by
  unfold hsStep
  split <;> split <;> omega

theorem hsStep_mono_right (a : Nat) {b₁ b₂ : Nat} (h : b₁ ≤ b₂) :
    hsStep a b₁ ≤ hsStep a b₂ := by
  rw [hsStep_comm a b₁, hsStep_comm a b₂]
  exact hsStep_mono_left a h

theorem hsStep_le_max_succ (a b : Nat) : hsStep a b ≤ max a (b + 1) := by
  unfold hsStep
  split <;> omega

theorem hsStep_le_iff (a b k : Nat) :
    hsStep a b ≤ k ↔ 1 ≤ k ∧ a ≤ k ∧ b ≤ k ∧ (a < k ∨ b < k) := by
  unfold hsStep
  split <;> omega

theorem hs_zero_iff_leaf (s : Shape) : s.hs = 0 ↔ s = .leaf := by
  cases s with
  | leaf => simp [Shape.hs]
  | node l r =>
    simp only [Shape.hs, reduceCtorEq, iff_false]
    have h := hsStep_pos l.hs r.hs
    omega

theorem hs_le_height (s : Shape) : s.hs ≤ s.height := by
  induction s with
  | leaf => simp [Shape.hs, Shape.height]
  | node l r ihl ihr =>
    simp only [Shape.hs, Shape.height, hsStep]
    split <;> omega

theorem pow2_hs_le_size (s : Shape) : 2 ^ (s.hs + 1) ≤ s.size + 1 := by
  induction s with
  | leaf => decide
  | node l r ihl ihr =>
    simp only [Shape.hs, Shape.size, hsStep]
    by_cases heq : l.hs = r.hs
    · simp only [heq, ite_true]
      have hstep : 2 ^ (r.hs + 1 + 1) = 2 ^ (r.hs + 1) * 2 := Nat.pow_succ 2 (r.hs + 1)
      rw [heq] at ihl
      omega
    · simp only [heq, ite_false]
      by_cases hgt : r.hs ≤ l.hs
      · have hmax : max l.hs r.hs = l.hs := Nat.max_eq_left hgt
        rw [hmax]
        omega
      · have hmax : max l.hs r.hs = r.hs := Nat.max_eq_right (by omega)
        rw [hmax]
        omega

theorem size_le_pow_height (s : Shape) : s.size + 1 ≤ 2 ^ (s.height + 1) := by
  induction s with
  | leaf => decide
  | node l r ihl ihr =>
    simp only [Shape.size, Shape.height]
    have h1 : 2 ^ (l.height + 1) ≤ 2 ^ (max l.height r.height + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (r.height + 1) ≤ 2 ^ (max l.height r.height + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : 2 ^ (1 + max l.height r.height + 1) = 2 ^ (max l.height r.height + 1) * 2 := by
      have : 1 + max l.height r.height + 1 = (max l.height r.height + 1) + 1 := by omega
      rw [this, Nat.pow_succ]
    omega

/-! ## Single-hole contexts and repetition stabilization -/

inductive ShapeCtx where
  | hole : ShapeCtx
  | stepL (r : Shape) (outer : ShapeCtx) : ShapeCtx
  | stepR (l : Shape) (outer : ShapeCtx) : ShapeCtx
  deriving DecidableEq

def plugShape : ShapeCtx → Shape → Shape
  | .hole, s => s
  | .stepL r outer, s => plugShape outer (.node s r)
  | .stepR l outer, s => plugShape outer (.node l s)

def evalCtxHS : ShapeCtx → Nat → Nat
  | .hole, h => h
  | .stepL r outer, h => evalCtxHS outer (hsStep h r.hs)
  | .stepR l outer, h => evalCtxHS outer (hsStep l.hs h)

def maxSideHS : ShapeCtx → Nat
  | .hole => 0
  | .stepL r outer => max r.hs (maxSideHS outer)
  | .stepR l outer => max l.hs (maxSideHS outer)

theorem plugShape_hs (c : ShapeCtx) (s : Shape) :
    (plugShape c s).hs = evalCtxHS c s.hs := by
  induction c generalizing s with
  | hole => rfl
  | stepL r outer ih =>
    simp only [plugShape, evalCtxHS, ih, Shape.hs]
  | stepR l outer ih =>
    simp only [plugShape, evalCtxHS, ih, Shape.hs]

theorem evalCtxHS_mono (c : ShapeCtx) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    evalCtxHS c h₁ ≤ evalCtxHS c h₂ := by
  induction c generalizing h₁ h₂ with
  | hole => exact hle
  | stepL r outer ih => exact ih (hsStep_mono_left r.hs hle)
  | stepR l outer ih => exact ih (hsStep_mono_right l.hs hle)

theorem evalCtxHS_ge_maxSide (c : ShapeCtx) (h : Nat) :
    max h (maxSideHS c) ≤ evalCtxHS c h := by
  induction c generalizing h with
  | hole => simp [evalCtxHS, maxSideHS]
  | stepL r outer ih =>
    simp only [evalCtxHS, maxSideHS]
    have h1 := ih (hsStep h r.hs)
    have h2 := hsStep_ge_left h r.hs
    have h3 := hsStep_ge_right h r.hs
    omega
  | stepR l outer ih =>
    simp only [evalCtxHS, maxSideHS]
    have h1 := ih (hsStep l.hs h)
    have h2 := hsStep_ge_left l.hs h
    have h3 := hsStep_ge_right l.hs h
    omega

theorem evalCtxHS_le_succ_maxSide (c : ShapeCtx) (h : Nat) :
    evalCtxHS c h ≤ max h (maxSideHS c + 1) := by
  induction c generalizing h with
  | hole => simp [evalCtxHS, maxSideHS]; omega
  | stepL r outer ih =>
    simp only [evalCtxHS, maxSideHS]
    have h1 := ih (hsStep h r.hs)
    have h2 := hsStep_le_max_succ h r.hs
    omega
  | stepR l outer ih =>
    simp only [evalCtxHS, maxSideHS]
    have h1 := ih (hsStep l.hs h)
    have h2 : hsStep l.hs h ≤ max h (l.hs + 1) := by
      rw [hsStep_comm]
      exact hsStep_le_max_succ h l.hs
    omega

theorem evalCtxHS_fixed_gt (c : ShapeCtx) (h : Nat) (hgt : maxSideHS c < h) :
    evalCtxHS c h = h := by
  induction c generalizing h with
  | hole => rfl
  | stepL r outer ih =>
    simp only [maxSideHS] at hgt
    have hstep : hsStep h r.hs = h := by
      unfold hsStep
      split <;> omega
    simp only [evalCtxHS, hstep]
    exact ih h (by omega)
  | stepR l outer ih =>
    simp only [maxSideHS] at hgt
    have hstep : hsStep l.hs h = h := by
      unfold hsStep
      split <;> omega
    simp only [evalCtxHS, hstep]
    exact ih h (by omega)

theorem evalCtxHS_bump_at_maxSide (c : ShapeCtx) (hne : c ≠ .hole) (h : Nat)
    (hge : maxSideHS c ≤ h) :
    maxSideHS c + 1 ≤ evalCtxHS c h := by
  induction c generalizing h with
  | hole => exact absurd rfl hne
  | stepL r outer ih =>
    simp only [maxSideHS] at hge ⊢
    simp only [evalCtxHS]
    cases outer with
    | hole =>
      simp only [evalCtxHS, maxSideHS] at hge ⊢
      unfold hsStep; split <;> omega
    | stepL r' outer' =>
      by_cases hcmp : maxSideHS (.stepL r' outer') ≤ r.hs
      · have hstep : r.hs + 1 ≤ hsStep h r.hs := by
          unfold hsStep; split <;> omega
        have hge' := evalCtxHS_ge_maxSide (.stepL r' outer') (hsStep h r.hs)
        omega
      · have hih := ih (by simp) (hsStep h r.hs) (by
          have hgl := hsStep_ge_left h r.hs
          omega)
        omega
    | stepR l' outer' =>
      by_cases hcmp : maxSideHS (.stepR l' outer') ≤ r.hs
      · have hstep : r.hs + 1 ≤ hsStep h r.hs := by
          unfold hsStep; split <;> omega
        have hge' := evalCtxHS_ge_maxSide (.stepR l' outer') (hsStep h r.hs)
        omega
      · have hih := ih (by simp) (hsStep h r.hs) (by
          have hgl := hsStep_ge_left h r.hs
          omega)
        omega
  | stepR l outer ih =>
    simp only [maxSideHS] at hge ⊢
    simp only [evalCtxHS]
    cases outer with
    | hole =>
      simp only [evalCtxHS, maxSideHS] at hge ⊢
      unfold hsStep; split <;> omega
    | stepL r' outer' =>
      by_cases hcmp : maxSideHS (.stepL r' outer') ≤ l.hs
      · have hstep : l.hs + 1 ≤ hsStep l.hs h := by
          unfold hsStep; split <;> omega
        have hge' := evalCtxHS_ge_maxSide (.stepL r' outer') (hsStep l.hs h)
        omega
      · have hih := ih (by simp) (hsStep l.hs h) (by
          have hgr := hsStep_ge_right l.hs h
          omega)
        omega
    | stepR l' outer' =>
      by_cases hcmp : maxSideHS (.stepR l' outer') ≤ l.hs
      · have hstep : l.hs + 1 ≤ hsStep l.hs h := by
          unfold hsStep; split <;> omega
        have hge' := evalCtxHS_ge_maxSide (.stepR l' outer') (hsStep l.hs h)
        omega
      · have hih := ih (by simp) (hsStep l.hs h) (by
          have hgr := hsStep_ge_right l.hs h
          omega)
        omega

def repeatCtxHS (c : ShapeCtx) : Nat → Nat → Nat
  | 0, h => h
  | m + 1, h => evalCtxHS c (repeatCtxHS c m h)

theorem repeatCtxHS_le (c : ShapeCtx) (m h : Nat) :
    repeatCtxHS c m h ≤ max h (maxSideHS c + 1) := by
  induction m with
  | zero => simp [repeatCtxHS]; omega
  | succ m ih =>
    simp only [repeatCtxHS]
    have h1 := evalCtxHS_le_succ_maxSide c (repeatCtxHS c m h)
    omega

theorem repeatCtxHS_stabilize (c : ShapeCtx) (hne : c ≠ .hole) (m h : Nat) (hm : 2 ≤ m) :
    repeatCtxHS c m h = max h (maxSideHS c + 1) := by
  by_cases hgt : maxSideHS c < h
  · have hfix : ∀ t, repeatCtxHS c t h = h := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => simp [repeatCtxHS, ih, evalCtxHS_fixed_gt c h hgt]
    rw [hfix m]
    omega
  · have h2 : repeatCtxHS c 2 h = maxSideHS c + 1 := by
      have h1ge : maxSideHS c ≤ repeatCtxHS c 1 h := by
        have := evalCtxHS_ge_maxSide c h
        simp only [repeatCtxHS] at this ⊢
        omega
      have h1le : repeatCtxHS c 1 h ≤ maxSideHS c + 1 := by
        have := evalCtxHS_le_succ_maxSide c h
        simp only [repeatCtxHS] at this ⊢
        omega
      have h2ge := evalCtxHS_bump_at_maxSide c hne (repeatCtxHS c 1 h) h1ge
      have h2le := evalCtxHS_le_succ_maxSide c (repeatCtxHS c 1 h)
      show evalCtxHS c (repeatCtxHS c 1 h) = maxSideHS c + 1
      omega
    have hge2 : ∀ t, repeatCtxHS c (2 + t) h = maxSideHS c + 1 := by
      intro t
      induction t with
      | zero => exact h2
      | succ t ih =>
        have hsucc : 2 + (t + 1) = (2 + t) + 1 := by omega
        rw [hsucc, repeatCtxHS, ih]
        exact evalCtxHS_fixed_gt c (maxSideHS c + 1) (by omega)
    have hdec : m = 2 + (m - 2) := by omega
    rw [hdec, hge2 (m - 2)]
    omega

/-! ## Constant-HS subinterval pigeonhole lemma -/

theorem monotone_const_subinterval (f : Nat → Nat)
    (hmono : ∀ i j, i ≤ j → f i ≤ f j) (k R : Nat)
    (hb : f ((k + 1) * R + k) ≤ k) :
    ∃ a, a + R ≤ (k + 1) * R + k ∧ ∀ i, a ≤ i → i ≤ a + R → f i = f a := by
  induction k with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    intro i _ hi
    have h1 := hmono 0 i (by omega)
    have h2 := hmono i R (by omega)
    simp at hb
    omega
  | succ k ih =>
    have hsplit : (k + 1 + 1) * R + (k + 1) = (k + 1) * R + k + R + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    by_cases hlow : f ((k + 1) * R + k) ≤ k
    · obtain ⟨a, ha, hconst⟩ := ih hlow
      exact ⟨a, by omega, hconst⟩
    · refine ⟨(k + 1) * R + k + 1, by omega, ?_⟩
      intro i hlo hhi
      have h1 := hmono ((k + 1) * R + k) ((k + 1) * R + k + 1) (by omega)
      have h2 := hmono ((k + 1) * R + k + 1) i hlo
      have h3 := hmono i ((k + 1 + 1) * R + (k + 1)) (by omega)
      omega

/-! ## Stratified R_pair, R_mark, and Q_sep -/

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def SameShape {α β : Type} (t₁ : Tree α) (t₂ : Tree β) : Prop :=
  t₁.shape = t₂.shape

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

inductive Ctx (Sym : Type) where
  | hole : Ctx Sym
  | stepL (x : Sym) (r : Tree Sym) (outer : Ctx Sym) : Ctx Sym
  | stepR (x : Sym) (l : Tree Sym) (outer : Ctx Sym) : Ctx Sym

def ctxShape {Sym : Type} : Ctx Sym → ShapeCtx
  | .hole => .hole
  | .stepL _ r outer => .stepL r.shape (ctxShape outer)
  | .stepR _ l outer => .stepR l.shape (ctxShape outer)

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

def evalCtx (A : TreeAut Q Sym) : Ctx Sym → Q → Q
  | .hole, q => q
  | .stepL x r outer, q => evalCtx A outer (A.intU q (evalU A r) x)
  | .stepR x l outer, q => evalCtx A outer (A.intU (evalU A l) q x)

def RPairExact (A : TreeAut Q Sym) (h : Nat) (p q : Q) : Prop :=
  ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ t₁.shape.hs = h ∧
    evalU A t₁ = p ∧ evalU A t₂ = q

def RPairLe (A : TreeAut Q Sym) (k : Nat) (p q : Q) : Prop :=
  ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ t₁.shape.hs ≤ k ∧
    evalU A t₁ = p ∧ evalU A t₂ = q

theorem rpairLe_iff_exists_exact (A : TreeAut Q Sym) (k : Nat) (p q : Q) :
    RPairLe A k p q ↔ ∃ h, h ≤ k ∧ RPairExact A h p q := by
  constructor
  · rintro ⟨t₁, t₂, hs, hle, h₁, h₂⟩
    exact ⟨t₁.shape.hs, hle, t₁, t₂, hs, rfl, h₁, h₂⟩
  · rintro ⟨h, hle, t₁, t₂, hs, heq, h₁, h₂⟩
    exact ⟨t₁, t₂, hs, heq ▸ hle, h₁, h₂⟩

theorem rpairLe_zero_iff (A : TreeAut Q Sym) (p q : Q) :
    RPairLe A 0 p q ↔ ∃ x₁ x₂ : Sym, A.leafU x₁ = p ∧ A.leafU x₂ = q := by
  constructor
  · rintro ⟨t₁, t₂, hs, hle, h₁, h₂⟩
    have hleaf1 : t₁.shape = .leaf := (hs_zero_iff_leaf t₁.shape).mp (by omega)
    cases t₁ with
    | leaf x₁ =>
      cases t₂ with
      | leaf x₂ => exact ⟨x₁, x₂, h₁, h₂⟩
      | node _ _ _ => simp [SameShape, Tree.shape] at hs
    | node _ _ _ => simp [Tree.shape] at hleaf1
  · rintro ⟨x₁, x₂, h₁, h₂⟩
    exact ⟨.leaf x₁, .leaf x₂, rfl, Nat.le_refl 0, h₁, h₂⟩

inductive RPairStep (A : TreeAut Q Sym) (R : Q → Q → Prop) : Q → Q → Prop where
  | base {p q : Q} : R p q → RPairStep A R p q
  | stepL {l₁ l₂ r₁ r₂ : Q} :
      RPairStep A R l₁ l₂ → R r₁ r₂ → (x₁ x₂ : Sym) →
      RPairStep A R (A.intU l₁ r₁ x₁) (A.intU l₂ r₂ x₂)
  | stepR {l₁ l₂ r₁ r₂ : Q} :
      R l₁ l₂ → RPairStep A R r₁ r₂ → (x₁ x₂ : Sym) →
      RPairStep A R (A.intU l₁ r₁ x₁) (A.intU l₂ r₂ x₂)

theorem rpairLe_succ_iff_step (A : TreeAut Q Sym) (k : Nat) (p q : Q) :
    RPairLe A (k + 1) p q ↔ RPairStep A (RPairLe A k) p q := by
  constructor
  · rintro ⟨t₁, t₂, hs, hle, h₁, h₂⟩
    induction t₁ generalizing t₂ p q with
    | leaf x₁ =>
      exact RPairStep.base ⟨.leaf x₁, t₂, hs, by simp [Tree.shape, Shape.hs], h₁, h₂⟩
    | node x₁ l₁ r₁ ihl ihr =>
      cases t₂ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node x₂ l₂ r₂ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        simp only [Tree.shape, Shape.hs] at hle
        simp only [evalU] at h₁ h₂
        subst h₁; subst h₂
        have hbounds := (hsStep_le_iff l₁.shape.hs r₁.shape.hs (k + 1)).mp hle
        rcases hbounds.2.2.2 with hltL | hltR
        · exact RPairStep.stepR
            ⟨l₁, l₂, hs.1, by omega, rfl, rfl⟩
            (ihr _ _ r₂ hs.2 hbounds.2.2.1 rfl rfl) x₁ x₂
        · exact RPairStep.stepL
            (ihl _ _ l₂ hs.1 hbounds.2.1 rfl rfl)
            ⟨r₁, r₂, hs.2, by omega, rfl, rfl⟩ x₁ x₂
  · intro h
    induction h with
    | base hr =>
      obtain ⟨t₁, t₂, hs, hle, h₁, h₂⟩ := hr
      exact ⟨t₁, t₂, hs, by omega, h₁, h₂⟩
    | stepL _ hr x₁ x₂ ih =>
      obtain ⟨l₁, l₂, hsl, hlel, hl₁, hl₂⟩ := ih
      obtain ⟨r₁, r₂, hsr, hler, hr₁, hr₂⟩ := hr
      unfold SameShape at hsl hsr
      exact ⟨.node x₁ l₁ r₁, .node x₂ l₂ r₂,
        by simp [SameShape, Tree.shape, hsl, hsr],
        (hsStep_le_iff l₁.shape.hs r₁.shape.hs (k + 1)).mpr ⟨by omega, hlel, by omega, Or.inr (by omega)⟩,
        by simp [evalU, hl₁, hr₁], by simp [evalU, hl₂, hr₂]⟩
    | stepR hl _ x₁ x₂ ih =>
      obtain ⟨l₁, l₂, hsl, hlel, hl₁, hl₂⟩ := hl
      obtain ⟨r₁, r₂, hsr, hler, hr₁, hr₂⟩ := ih
      unfold SameShape at hsl hsr
      exact ⟨.node x₁ l₁ r₁, .node x₂ l₂ r₂,
        by simp [SameShape, Tree.shape, hsl, hsr],
        (hsStep_le_iff l₁.shape.hs r₁.shape.hs (k + 1)).mpr ⟨by omega, by omega, hler, Or.inl (by omega)⟩,
        by simp [evalU, hl₁, hr₁], by simp [evalU, hl₂, hr₂]⟩

def RMarkLe (A : TreeAut Q Sym) (k : Nat) (r₀ r₁ m₀ m₁ : Q) : Prop :=
  ∃ t₀ t₁ p, SameShape t₀ t₁ ∧ t₀.shape.hs ≤ k ∧ ValidPos t₀.shape p ∧
    evalU A t₀ = r₀ ∧ evalU A t₁ = r₁ ∧
    evalM A t₀ p = m₀ ∧ evalM A t₁ p = m₁

inductive RMarkExactPath (A : TreeAut Q Sym) : Nat → Q → Q → Q → Q → Prop where
  | baseLeaf (x₀ x₁ : Sym) :
      RMarkExactPath A 0 (A.leafU x₀) (A.leafU x₁) (A.leafM x₀) (A.leafM x₁)
  | baseInt {hl hr : Nat} {l₀ l₁ w₀ w₁ : Q} :
      RPairExact A hl l₀ l₁ → RPairExact A hr w₀ w₁ → (x₀ x₁ : Sym) →
      RMarkExactPath A (hsStep hl hr)
        (A.intU l₀ w₀ x₀) (A.intU l₁ w₁ x₁)
        (A.intM l₀ w₀ x₀) (A.intM l₁ w₁ x₁)
  | stepLeft {hu hr : Nat} {u₀ u₁ m₀ m₁ w₀ w₁ : Q} :
      RMarkExactPath A hu u₀ u₁ m₀ m₁ → RPairExact A hr w₀ w₁ → (x₀ x₁ : Sym) →
      RMarkExactPath A (hsStep hu hr)
        (A.intU u₀ w₀ x₀) (A.intU u₁ w₁ x₁)
        (A.intU m₀ w₀ x₀) (A.intU m₁ w₁ x₁)
  | stepRight {hl hu : Nat} {w₀ w₁ u₀ u₁ m₀ m₁ : Q} :
      RPairExact A hl w₀ w₁ → RMarkExactPath A hu u₀ u₁ m₀ m₁ → (x₀ x₁ : Sym) →
      RMarkExactPath A (hsStep hl hu)
        (A.intU w₀ u₀ x₀) (A.intU w₁ u₁ x₁)
        (A.intU w₀ m₀ x₀) (A.intU w₁ m₁ x₁)

theorem rmarkExact_iff_path (A : TreeAut Q Sym) (h : Nat) (r₀ r₁ m₀ m₁ : Q) :
    (∃ t₀ t₁ p, SameShape t₀ t₁ ∧ t₀.shape.hs = h ∧ ValidPos t₀.shape p ∧
      evalU A t₀ = r₀ ∧ evalU A t₁ = r₁ ∧
      evalM A t₀ p = m₀ ∧ evalM A t₁ p = m₁) ↔
    RMarkExactPath A h r₀ r₁ m₀ m₁ := by
  constructor
  · rintro ⟨t₀, t₁, p, hs, hh, hv, hu₀, hu₁, hm₀, hm₁⟩
    induction t₀ generalizing t₁ p h r₀ r₁ m₀ m₁ with
    | leaf x₀ =>
      cases t₁ with
      | leaf x₁ =>
        cases p with
        | here =>
          simp only [Tree.shape, Shape.hs] at hh
          simp only [evalU, evalM] at hu₀ hu₁ hm₀ hm₁
          subst hh; subst hu₀; subst hu₁; subst hm₀; subst hm₁
          exact RMarkExactPath.baseLeaf x₀ x₁
        | left _ => simp [Tree.shape, ValidPos] at hv
        | right _ => simp [Tree.shape, ValidPos] at hv
      | node _ _ _ => simp [SameShape, Tree.shape] at hs
    | node x₀ l₀ w₀ ihl ihw =>
      cases t₁ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node x₁ l₁ w₁ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        simp only [Tree.shape, Shape.hs] at hh
        subst hh
        cases p with
        | here =>
          simp only [evalU, evalM] at hu₀ hu₁ hm₀ hm₁
          subst hu₀; subst hu₁; subst hm₀; subst hm₁
          exact RMarkExactPath.baseInt
            ⟨l₀, l₁, hs.1, rfl, rfl, rfl⟩
            ⟨w₀, w₁, hs.2, rfl, rfl, rfl⟩ x₀ x₁
        | left p' =>
          simp only [Tree.shape, ValidPos] at hv
          simp only [evalU, evalM] at hu₀ hu₁ hm₀ hm₁
          subst hu₀; subst hu₁; subst hm₀; subst hm₁
          exact RMarkExactPath.stepLeft
            (ihl _ _ _ _ _ l₁ p' hs.1 rfl hv rfl rfl rfl rfl)
            ⟨w₀, w₁, hs.2, rfl, rfl, rfl⟩ x₀ x₁
        | right p' =>
          simp only [Tree.shape, ValidPos] at hv
          simp only [evalU, evalM] at hu₀ hu₁ hm₀ hm₁
          subst hu₀; subst hu₁; subst hm₀; subst hm₁
          exact RMarkExactPath.stepRight
            ⟨l₀, l₁, hs.1, rfl, rfl, rfl⟩
            (ihw _ _ _ _ _ w₁ p' hs.2 rfl hv rfl rfl rfl rfl) x₀ x₁
  · intro hp
    induction hp with
    | baseLeaf x₀ x₁ =>
      exact ⟨.leaf x₀, .leaf x₁, .here, rfl, rfl, trivial, rfl, rfl, rfl, rfl⟩
    | baseInt hl hw x₀ x₁ =>
      obtain ⟨l₀, l₁, hsl, hhl, huL₀, huL₁⟩ := hl
      obtain ⟨w₀, w₁, hsw, hhw, huW₀, huW₁⟩ := hw
      unfold SameShape at hsl hsw
      exact ⟨.node x₀ l₀ w₀, .node x₁ l₁ w₁, .here,
        by simp [SameShape, Tree.shape, hsl, hsw],
        by simp [Tree.shape, Shape.hs, hhl, hhw],
        trivial,
        by simp [evalU, huL₀, huW₀], by simp [evalU, huL₁, huW₁],
        by simp [evalM, huL₀, huW₀], by simp [evalM, huL₁, huW₁]⟩
    | stepLeft _ hw x₀ x₁ ih =>
      obtain ⟨u₀, u₁, p', hsu, hhu, hvu, hu₀, hu₁, hm₀, hm₁⟩ := ih
      obtain ⟨w₀, w₁, hsw, hhw, hw₀, hw₁⟩ := hw
      unfold SameShape at hsu hsw
      exact ⟨.node x₀ u₀ w₀, .node x₁ u₁ w₁, .left p',
        by simp [SameShape, Tree.shape, hsu, hsw],
        by simp [Tree.shape, Shape.hs, hhu, hhw],
        by simp [Tree.shape, ValidPos, hvu],
        by simp [evalU, hu₀, hw₀], by simp [evalU, hu₁, hw₁],
        by simp [evalM, hm₀, hw₀], by simp [evalM, hm₁, hw₁]⟩
    | stepRight hw _ x₀ x₁ ih =>
      obtain ⟨w₀, w₁, hsw, hhw, hw₀, hw₁⟩ := hw
      obtain ⟨u₀, u₁, p', hsu, hhu, hvu, hu₀, hu₁, hm₀, hm₁⟩ := ih
      unfold SameShape at hsw hsu
      exact ⟨.node x₀ w₀ u₀, .node x₁ w₁ u₁, .right p',
        by simp [SameShape, Tree.shape, hsw, hsu],
        by simp [Tree.shape, Shape.hs, hhw, hhu],
        by simp [Tree.shape, ValidPos, hvu],
        by simp [evalU, hw₀, hu₀], by simp [evalU, hw₁, hu₁],
        by simp [evalM, hw₀, hm₀], by simp [evalM, hw₁, hm₁]⟩

theorem rmarkLe_iff_exact_path (A : TreeAut Q Sym) (k : Nat) (r₀ r₁ m₀ m₁ : Q) :
    RMarkLe A k r₀ r₁ m₀ m₁ ↔ ∃ h, h ≤ k ∧ RMarkExactPath A h r₀ r₁ m₀ m₁ := by
  constructor
  · rintro ⟨t₀, t₁, p, hs, hle, hv, hu₀, hu₁, hm₀, hm₁⟩
    refine ⟨t₀.shape.hs, hle, ?_⟩
    exact (rmarkExact_iff_path A t₀.shape.hs r₀ r₁ m₀ m₁).mp
      ⟨t₀, t₁, p, hs, rfl, hv, hu₀, hu₁, hm₀, hm₁⟩
  · rintro ⟨h, hle, hp⟩
    obtain ⟨t₀, t₁, p, hs, hh, hv, hu₀, hu₁, hm₀, hm₁⟩ :=
      (rmarkExact_iff_path A h r₀ r₁ m₀ m₁).mpr hp
    exact ⟨t₀, t₁, p, hs, hh ▸ hle, hv, hu₀, hu₁, hm₀, hm₁⟩

def QSepHS (A : TreeAut Q Sym) (k h₀ : Nat) (t₀ t₁ : Q) : Prop :=
  ∃ c : Ctx Sym, evalCtxHS (ctxShape c) h₀ ≤ k ∧
    A.out (evalCtx A c t₀) ≠ A.out (evalCtx A c t₁)

inductive QSepPathHS (A : TreeAut Q Sym) (k : Nat) : Nat → Q → Q → Prop where
  | diff {h : Nat} {u₀ u₁ : Q} :
      h ≤ k → A.out u₀ ≠ A.out u₁ → QSepPathHS A k h u₀ u₁
  | stepLeft {h hr : Nat} {u₀ u₁ r : Q} :
      RPairExact A hr r r → (x : Sym) →
      QSepPathHS A k (hsStep h hr) (A.intU u₀ r x) (A.intU u₁ r x) →
      QSepPathHS A k h u₀ u₁
  | stepRight {h hl : Nat} {u₀ u₁ l : Q} :
      RPairExact A hl l l → (x : Sym) →
      QSepPathHS A k (hsStep hl h) (A.intU l u₀ x) (A.intU l u₁ x) →
      QSepPathHS A k h u₀ u₁

theorem qsepHS_iff_path (A : TreeAut Q Sym) (k h₀ : Nat) (t₀ t₁ : Q) :
    QSepHS A k h₀ t₀ t₁ ↔ QSepPathHS A k h₀ t₀ t₁ := by
  constructor
  · rintro ⟨c, hle, hc⟩
    induction c generalizing h₀ t₀ t₁ with
    | hole =>
      exact QSepPathHS.diff hle hc
    | stepL x r outer ih =>
      simp only [ctxShape, evalCtxHS] at hle
      simp only [evalCtx] at hc
      exact QSepPathHS.stepLeft ⟨r, r, rfl, rfl, rfl, rfl⟩ x (ih _ _ _ hle hc)
    | stepR x l outer ih =>
      simp only [ctxShape, evalCtxHS] at hle
      simp only [evalCtx] at hc
      exact QSepPathHS.stepRight ⟨l, l, rfl, rfl, rfl, rfl⟩ x (ih _ _ _ hle hc)
  · intro hp
    induction hp with
    | diff hle hd =>
      exact ⟨.hole, hle, hd⟩
    | stepLeft hr x _ ih =>
      obtain ⟨r, _, _, hhr, hrq, _⟩ := hr
      obtain ⟨outer, hle, houter⟩ := ih
      exact ⟨.stepL x r outer,
        by simp only [ctxShape, evalCtxHS, hhr]; exact hle,
        by simp only [evalCtx, hrq]; exact houter⟩
    | stepRight hl x _ ih =>
      obtain ⟨l, _, _, hhl, hlq, _⟩ := hl
      obtain ⟨outer, hle, houter⟩ := ih
      exact ⟨.stepR x l outer,
        by simp only [ctxShape, evalCtxHS, hhl]; exact hle,
        by simp only [evalCtx, hlq]; exact houter⟩

end Eval

#print axioms hsStep_le_iff
#print axioms hs_zero_iff_leaf
#print axioms hs_le_height
#print axioms pow2_hs_le_size
#print axioms size_le_pow_height
#print axioms plugShape_hs
#print axioms evalCtxHS_le_succ_maxSide
#print axioms evalCtxHS_bump_at_maxSide
#print axioms repeatCtxHS_stabilize
#print axioms monotone_const_subinterval
#print axioms rpairLe_zero_iff
#print axioms rpairLe_succ_iff_step
#print axioms rmarkExact_iff_path
#print axioms rmarkLe_iff_exact_path
#print axioms qsepHS_iff_path
end Strahler
