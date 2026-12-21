import Std
/- No mathlib. Standalone formalization for R9 Phase 4:
   Sharp witness-size bounds W(s, k) under bounded Horton-Strahler number HS <= k:
   - Pascal sum recurrence pascalSum(H, k) and Pascal tree pascalTree(D, k)
     with exact leaves = pascalSum(D, k) and HS = min(D, k).
   - Upper bound: for every binary tree shape S, leaves(S) <= pascalSum(height(S), HS(S))
     and size(S) + 1 <= 2 * pascalSum(height(S), HS(S)).
   - HS-preserving unordered-pair pruning for arbitrary finite automata:
     every (p, q) in RPairLe(A, k) has a common-shape witness of HS <= k,
     height <= s(s+1)/2 - 1, and size + 1 <= 2 * pascalSum(s(s+1)/2 - 1, k).
   - Matching lower bound CoprimePascal(m, n, k) with coprime m, n >= 2, k >= 1
     and s = (m + n)(k + 1) + 1 states:
     every common-shape witness of (A(m-1, k), B(n-1, k)) has
     leaves >= pascalSum(m*n - 1, k) and size + 1 >= 2 * pascalSum(m*n - 1, k),
     attained exactly by pascalTree(m*n - 1, k) with HS = min(m*n - 1, k) <= k. -/
namespace BoundedWitness
set_option maxHeartbeats 2000000

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

def Shape.size : Shape → Nat
  | .leaf => 1
  | .node l r => 1 + l.size + r.size

def Shape.leaves : Shape → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

def Shape.height : Shape → Nat
  | .leaf => 0
  | .node l r => 1 + max l.height r.height

def hsStep (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

def Shape.hs : Shape → Nat
  | .leaf => 0
  | .node l r => hsStep l.hs r.hs

theorem shape_size_pos (s : Shape) : 1 ≤ s.size := by
  cases s <;> simp [Shape.size] <;> omega

theorem shape_leaves_pos (s : Shape) : 1 ≤ s.leaves := by
  induction s with
  | leaf => simp [Shape.leaves]
  | node l r ihl ihr => simp [Shape.leaves]; omega

theorem size_add_one_eq_two_leaves (s : Shape) : s.size + 1 = 2 * s.leaves := by
  induction s with
  | leaf => rfl
  | node l r ihl ihr => simp [Shape.size, Shape.leaves]; omega

theorem hsStep_ge_left (a b : Nat) : a ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_ge_right (a b : Nat) : b ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_mono {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    hsStep a b ≤ hsStep a' b' := by
  unfold hsStep; split <;> split <;> omega

theorem hsStep_le_iff (a b k : Nat) :
    hsStep a b ≤ k ↔ 1 ≤ k ∧ a ≤ k ∧ b ≤ k ∧ (a < k ∨ b < k) := by
  unfold hsStep; split <;> omega

theorem hs_zero_iff_leaf (s : Shape) : s.hs = 0 ↔ s = .leaf := by
  cases s with
  | leaf => simp [Shape.hs]
  | node l r => simp [Shape.hs, hsStep]; split <;> omega

theorem hs_le_height (s : Shape) : s.hs ≤ s.height := by
  induction s with
  | leaf => simp [Shape.hs, Shape.height]
  | node l r ihl ihr =>
    simp only [Shape.hs, Shape.height, hsStep]
    split <;> omega

/-! ## Pascal sum and extremal Pascal trees -/

def pascalSum : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | h + 1, k + 1 => pascalSum h (k + 1) + pascalSum h k

theorem pascalSum_zero_right (h : Nat) : pascalSum h 0 = 1 := by
  cases h <;> rfl

theorem pascalSum_ge_one (h k : Nat) : 1 ≤ pascalSum h k := by
  induction h generalizing k with
  | zero => simp [pascalSum]
  | succ h ih =>
    cases k with
    | zero => simp [pascalSum]
    | succ k =>
      simp only [pascalSum]
      have h1 := ih (k + 1)
      omega

theorem pascalSum_mono_right (h : Nat) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    pascalSum h k₁ ≤ pascalSum h k₂ := by
  induction h generalizing k₁ k₂ with
  | zero => simp [pascalSum]
  | succ h ih =>
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero => simp [pascalSum]
      | succ k₂ =>
        simp only [pascalSum]
        have h1 := pascalSum_ge_one h (k₂ + 1)
        have h2 := pascalSum_ge_one h k₂
        omega
    | succ k₁ =>
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        simp only [pascalSum]
        have h1 := ih (by omega : k₁ + 1 ≤ k₂ + 1)
        have h2 := ih (by omega : k₁ ≤ k₂)
        omega

theorem pascalSum_mono_left {h₁ h₂ : Nat} (hh : h₁ ≤ h₂) (k : Nat) :
    pascalSum h₁ k ≤ pascalSum h₂ k := by
  induction h₂ generalizing h₁ k with
  | zero =>
    have : h₁ = 0 := by omega
    subst this; simp [pascalSum]
  | succ h₂ ih =>
    cases Nat.eq_or_lt_of_le hh with
    | inl heq => subst heq; exact Nat.le_refl _
    | inr hlt =>
      have hle : h₁ ≤ h₂ := by omega
      have hstep : pascalSum h₂ k ≤ pascalSum (h₂ + 1) k := by
        cases k with
        | zero => rw [pascalSum_zero_right, pascalSum_zero_right]; exact Nat.le_refl 1
        | succ k => simp [pascalSum]
      exact Nat.le_trans (ih hle k) hstep

theorem pascalSum_eq_pow_of_le {h k : Nat} (hle : h ≤ k) : pascalSum h k = 2 ^ h := by
  induction h generalizing k with
  | zero => simp [pascalSum]
  | succ h ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [pascalSum]
      rw [ih (by omega : h ≤ k + 1), ih (by omega : h ≤ k), Nat.pow_succ]
      omega

def pascalTree : Nat → Nat → Shape
  | 0, _ => .leaf
  | _, 0 => .leaf
  | d + 1, k + 1 => .node (pascalTree d (k + 1)) (pascalTree d k)

theorem pascalTree_leaves (d k : Nat) : (pascalTree d k).leaves = pascalSum d k := by
  induction d generalizing k with
  | zero => simp [pascalTree, Shape.leaves, pascalSum]
  | succ d ih =>
    cases k with
    | zero => simp [pascalTree, Shape.leaves, pascalSum]
    | succ k => simp [pascalTree, Shape.leaves, pascalSum, ih]

theorem pascalTree_size (d k : Nat) : (pascalTree d k).size + 1 = 2 * pascalSum d k := by
  rw [size_add_one_eq_two_leaves, pascalTree_leaves]

theorem pascalTree_hs (d k : Nat) : (pascalTree d k).hs = Nat.min d k := by
  induction d generalizing k with
  | zero => simp [pascalTree, Shape.hs]
  | succ d ih =>
    cases k with
    | zero => simp [pascalTree, Shape.hs]
    | succ k =>
      simp only [pascalTree, Shape.hs, ih, hsStep]
      by_cases hdk : d < k
      · have h1 : Nat.min d (k + 1) = d := Nat.min_eq_left (by omega)
        have h2 : Nat.min d k = d := Nat.min_eq_left (by omega)
        have h3 : Nat.min (d + 1) (k + 1) = d + 1 := Nat.min_eq_left (by omega)
        simp only [h1, h2, h3, ↓reduceIte]
      · by_cases heq : d = k
        · subst heq
          have h1 : Nat.min d (d + 1) = d := Nat.min_eq_left (by omega)
          have h2 : Nat.min d d = d := Nat.min_self d
          have h3 : Nat.min (d + 1) (d + 1) = d + 1 := Nat.min_self (d + 1)
          simp only [h1, h2, h3, ↓reduceIte]
        · have h1 : Nat.min d (k + 1) = k + 1 := Nat.min_eq_right (by omega)
          have h2 : Nat.min d k = k := Nat.min_eq_right (by omega)
          have h3 : Nat.min (d + 1) (k + 1) = k + 1 := Nat.min_eq_right (by omega)
          have hne : k + 1 ≠ k := by omega
          simp only [h1, h2, h3, hne, ↓reduceIte]
          omega

/-! ## Exact Pascal upper bound on leaves and node count -/

theorem leaves_le_pascal (s : Shape) : s.leaves ≤ pascalSum s.height s.hs := by
  induction s with
  | leaf => simp [Shape.leaves, Shape.height, Shape.hs, pascalSum]
  | node l r ihl ihr =>
    simp only [Shape.leaves, Shape.height, Shape.hs]
    have hlH : l.height ≤ max l.height r.height := Nat.le_max_left _ _
    have hrH : r.height ≤ max l.height r.height := Nat.le_max_right _ _
    have h1H : 1 + max l.height r.height = max l.height r.height + 1 := by omega
    rw [h1H]
    by_cases heq : l.hs = r.hs
    · simp only [hsStep, heq, ↓reduceIte, pascalSum]
      have h1 : l.leaves ≤ pascalSum (max l.height r.height) r.hs := by
        rw [← heq]; exact Nat.le_trans ihl (pascalSum_mono_left hlH _)
      have h2 : r.leaves ≤ pascalSum (max l.height r.height) r.hs :=
        Nat.le_trans ihr (pascalSum_mono_left hrH _)
      have hm := pascalSum_mono_right (max l.height r.height) (by omega : r.hs ≤ r.hs + 1)
      omega
    · simp only [hsStep, heq, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · have hmax : max l.hs r.hs = r.hs := Nat.max_eq_right (Nat.le_of_lt hlt)
        rw [hmax]
        cases hr : r.hs with
        | zero => omega
        | succ k =>
          have hl_le : l.hs ≤ k := by omega
          have h1 : l.leaves ≤ pascalSum (max l.height r.height) k :=
            Nat.le_trans ihl (Nat.le_trans (pascalSum_mono_left hlH _)
              (pascalSum_mono_right (max l.height r.height) hl_le))
          have h2 : r.leaves ≤ pascalSum (max l.height r.height) (k + 1) := by
            rw [← hr]; exact Nat.le_trans ihr (pascalSum_mono_left hrH _)
          rw [pascalSum]
          omega
      · have hmax : max l.hs r.hs = l.hs := Nat.max_eq_left (Nat.le_of_lt hgt)
        rw [hmax]
        cases hl : l.hs with
        | zero => omega
        | succ k =>
          have hr_le : r.hs ≤ k := by omega
          have h1 : l.leaves ≤ pascalSum (max l.height r.height) (k + 1) := by
            rw [← hl]; exact Nat.le_trans ihl (pascalSum_mono_left hlH _)
          have h2 : r.leaves ≤ pascalSum (max l.height r.height) k :=
            Nat.le_trans ihr (Nat.le_trans (pascalSum_mono_left hrH _)
              (pascalSum_mono_right (max l.height r.height) hr_le))
          rw [pascalSum]
          omega

theorem size_le_pascal (s : Shape) : s.size + 1 ≤ 2 * pascalSum s.height s.hs := by
  rw [size_add_one_eq_two_leaves]
  have h := leaves_le_pascal s
  omega

/-! ## Subtree paths and HS monotonicity -/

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

def Path.append : Path → Path → Path
  | .here, q => q
  | .left p, q => .left (p.append q)
  | .right p, q => .right (p.append q)

def ValidPos : Shape → Path → Prop
  | _, .here => True
  | .leaf, .left _ => False
  | .leaf, .right _ => False
  | .node l _, .left p => ValidPos l p
  | .node _ r, .right p => ValidPos r p

def subtreeAt {α : Type} : Tree α → Path → Tree α
  | t, .here => t
  | .leaf x, _ => .leaf x
  | .node _ l _, .left p => subtreeAt l p
  | .node _ _ r, .right p => subtreeAt r p

def replaceAt {α : Type} : Tree α → Path → Tree α → Tree α
  | _, .here, u => u
  | .leaf x, _, _ => .leaf x
  | .node x l r, .left p, u => .node x (replaceAt l p u) r
  | .node x l r, .right p, u => .node x l (replaceAt r p u)

def shapeAt : Shape → Path → Shape
  | s, .here => s
  | .leaf, _ => .leaf
  | .node l _, .left p => shapeAt l p
  | .node _ r, .right p => shapeAt r p

def replaceShape : Shape → Path → Shape → Shape
  | _, .here, u => u
  | .leaf, _, _ => .leaf
  | .node l r, .left p, u => .node (replaceShape l p u) r
  | .node l r, .right p, u => .node l (replaceShape r p u)

theorem shapeAt_eq {α : Type} (t : Tree α) (p : Path) :
    (subtreeAt t p).shape = shapeAt t.shape p := by
  induction t generalizing p with
  | leaf x => cases p <;> rfl
  | node x l r ihl ihr =>
    cases p with
    | here => rfl
    | left p => exact ihl p
    | right p => exact ihr p

theorem replaceShape_eq {α : Type} (t : Tree α) (p : Path) (u : Tree α) :
    (replaceAt t p u).shape = replaceShape t.shape p u.shape := by
  induction t generalizing p with
  | leaf x => cases p <;> rfl
  | node x l r ihl ihr =>
    cases p with
    | here => rfl
    | left p => simp [replaceAt, replaceShape, Tree.shape, ihl p]
    | right p => simp [replaceAt, replaceShape, Tree.shape, ihr p]

theorem sameShape_subtreeAt {α β : Type} {t₁ : Tree α} {t₂ : Tree β} {p : Path}
    (hs : SameShape t₁ t₂) : SameShape (subtreeAt t₁ p) (subtreeAt t₂ p) := by
  unfold SameShape at hs ⊢
  rw [shapeAt_eq, shapeAt_eq, hs]

theorem sameShape_replaceAt {α β : Type} {t₁ : Tree α} {t₂ : Tree β} {u₁ : Tree α} {u₂ : Tree β}
    {p : Path} (hs : SameShape t₁ t₂) (hu : SameShape u₁ u₂) :
    SameShape (replaceAt t₁ p u₁) (replaceAt t₂ p u₂) := by
  unfold SameShape at hs hu ⊢
  rw [replaceShape_eq, replaceShape_eq, hs, hu]

theorem replaceShape_hs_le {s u : Shape} {p : Path} (hv : ValidPos s p)
    (hu : u.hs ≤ (shapeAt s p).hs) :
    (replaceShape s p u).hs ≤ s.hs := by
  induction s generalizing p with
  | leaf =>
    cases p with
    | here => simpa [replaceShape, shapeAt] using hu
    | left _ => exact False.elim hv
    | right _ => exact False.elim hv
  | node l r ihl ihr =>
    cases p with
    | here => simpa [replaceShape, shapeAt] using hu
    | left p =>
      simp only [replaceShape, Shape.hs]
      exact hsStep_mono (ihl hv hu) (Nat.le_refl _)
    | right p =>
      simp only [replaceShape, Shape.hs]
      exact hsStep_mono (Nat.le_refl _) (ihr hv hu)

theorem shapeAt_hs_le (s : Shape) {p : Path} (hv : ValidPos s p) :
    (shapeAt s p).hs ≤ s.hs := by
  induction s generalizing p with
  | leaf =>
    cases p with
    | here => simp [shapeAt]
    | left _ => exact False.elim hv
    | right _ => exact False.elim hv
  | node l r ihl ihr =>
    cases p with
    | here => simp [shapeAt]
    | left p =>
      simp only [shapeAt, Shape.hs]
      exact Nat.le_trans (ihl hv) (hsStep_ge_left _ _)
    | right p =>
      simp only [shapeAt, Shape.hs]
      exact Nat.le_trans (ihr hv) (hsStep_ge_right _ _)

theorem shapeAt_append (s : Shape) (p q : Path) (hv : ValidPos s p) :
    shapeAt s (p.append q) = shapeAt (shapeAt s p) q := by
  induction s generalizing p with
  | leaf =>
    cases p with
    | here => rfl
    | left _ => exact False.elim hv
    | right _ => exact False.elim hv
  | node l r ihl ihr =>
    cases p with
    | here => rfl
    | left p => exact ihl p hv
    | right p => exact ihr p hv

theorem replaceShape_size_lt {s u : Shape} {p : Path} (hv : ValidPos s p)
    (hlt : u.size < (shapeAt s p).size) :
    (replaceShape s p u).size < s.size := by
  induction s generalizing p with
  | leaf =>
    cases p with
    | here => simpa [replaceShape, shapeAt] using hlt
    | left _ => exact False.elim hv
    | right _ => exact False.elim hv
  | node l r ihl ihr =>
    cases p with
    | here => simpa [replaceShape, shapeAt] using hlt
    | left p =>
      have := ihl hv hlt
      simp [replaceShape, Shape.size]; omega
    | right p =>
      have := ihr hv hlt
      simp [replaceShape, Shape.size]; omega

private theorem shapeAt_size_lt_of_ne (sub : Shape) {q : Path}
    (hvq : ValidPos sub q) (hne : q ≠ .here) :
    (shapeAt sub q).size < sub.size := by
  induction sub generalizing q with
  | leaf =>
    cases q with
    | here => exact False.elim (hne rfl)
    | left _ => exact False.elim hvq
    | right _ => exact False.elim hvq
  | node l r ihl ihr =>
    cases q with
    | here => exact False.elim (hne rfl)
    | left q =>
      simp only [shapeAt, Shape.size]
      cases q with
      | here => simp [shapeAt]; omega
      | left q' =>
        have := ihl hvq (by intro h; cases h)
        simp only [shapeAt] at this
        omega
      | right q' =>
        have := ihl hvq (by intro h; cases h)
        simp only [shapeAt] at this
        omega
    | right q =>
      simp only [shapeAt, Shape.size]
      cases q with
      | here => simp [shapeAt]; omega
      | left q' =>
        have := ihr hvq (by intro h; cases h)
        simp only [shapeAt] at this
        omega
      | right q' =>
        have := ihr hvq (by intro h; cases h)
        simp only [shapeAt] at this
        omega

theorem shapeAt_strict_desc_size_lt (s : Shape) {p q : Path}
    (hvp : ValidPos s p) (hvq : ValidPos (shapeAt s p) q) (hne : q ≠ .here) :
    (shapeAt s (p.append q)).size < (shapeAt s p).size := by
  rw [shapeAt_append s p q hvp]
  exact shapeAt_size_lt_of_ne (shapeAt s p) hvq hne

/-! ## Finite automata and HS-preserving unordered-pair pruning -/

structure Auto (Q Sym : Type) where
  leafU : Sym → Q
  intU : Q → Q → Sym → Q

def evalU {Q Sym : Type} (A : Auto Q Sym) : Tree Sym → Q
  | .leaf x => A.leafU x
  | .node x l r => A.intU (evalU A l) (evalU A r) x

theorem evalU_replaceAt_congr {Q Sym : Type} (A : Auto Q Sym) (t u : Tree Sym) (p : Path)
    (hv : ValidPos t.shape p) (heq : evalU A u = evalU A (subtreeAt t p)) :
    evalU A (replaceAt t p u) = evalU A t := by
  induction t generalizing p with
  | leaf x =>
    cases p with
    | here => simpa [replaceAt, subtreeAt] using heq
    | left _ => exact False.elim hv
    | right _ => exact False.elim hv
  | node x l r ihl ihr =>
    cases p with
    | here => simpa [replaceAt, subtreeAt] using heq
    | left p => simp [replaceAt, evalU, ihl p hv heq]
    | right p => simp [replaceAt, evalU, ihr p hv heq]

def RPairLe {Q Sym : Type} (A : Auto Q Sym) (k : Nat) (p q : Q) : Prop :=
  ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ t₁.shape.hs ≤ k ∧ evalU A t₁ = p ∧ evalU A t₂ = q

private theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ n, P n → m ≤ n := by
  classical
  have aux : ∀ b, (∃ n, n ≤ b ∧ P n) → ∃ m, P m ∧ ∀ n, P n → m ≤ n := by
    intro b
    induction b with
    | zero =>
      rintro ⟨n, hn, hP⟩
      have : n = 0 := by omega
      subst this
      exact ⟨0, hP, fun _ _ => Nat.zero_le _⟩
    | succ b ih =>
      rintro ⟨n, hn, hP⟩
      by_cases hex : ∃ m, m ≤ b ∧ P m
      · exact ih hex
      · have hnb : n = b + 1 := by
          cases Nat.eq_or_lt_of_le hn with
          | inl heq => exact heq
          | inr hlt => exact False.elim (hex ⟨n, by omega, hP⟩)
        refine ⟨b + 1, hnb ▸ hP, ?_⟩
        intro k hk
        exact Nat.le_of_not_lt (fun hlt => hex ⟨k, by omega, hk⟩)
  rcases h with ⟨n, hP⟩
  exact aux n ⟨n, Nat.le_refl _, hP⟩

theorem rpairLe_exists_min_witness {Q Sym : Type} (A : Auto Q Sym) (k : Nat) (p q : Q)
    (hr : RPairLe A k p q) :
    ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ t₁.shape.hs ≤ k ∧ evalU A t₁ = p ∧ evalU A t₂ = q ∧
      ∀ u₁ u₂ : Tree Sym, SameShape u₁ u₂ → u₁.shape.hs ≤ k → evalU A u₁ = p → evalU A u₂ = q →
        t₁.shape.size ≤ u₁.shape.size := by
  have hex : ∃ n, ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ t₁.shape.hs ≤ k ∧
      evalU A t₁ = p ∧ evalU A t₂ = q ∧ t₁.shape.size = n := by
    rcases hr with ⟨t₁, t₂, hs, hhs, h1, h2⟩
    exact ⟨t₁.shape.size, t₁, t₂, hs, hhs, h1, h2, rfl⟩
  rcases exists_min_nat hex with ⟨m, ⟨t₁, t₂, hs, hhs, h1, h2, hsz⟩, hmin⟩
  refine ⟨t₁, t₂, hs, hhs, h1, h2, ?_⟩
  intro u₁ u₂ hus huhs hu1 hu2
  rw [hsz]
  exact hmin u₁.shape.size ⟨u₁, u₂, hus, huhs, hu1, hu2, rfl⟩

def upairsWith {α : Type} (a : α) : List α → List (α × α)
  | [] => []
  | b :: bs => (a, b) :: upairsWith a bs

def upairsFrom {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => (a, a) :: upairsWith a as ++ upairsFrom as

theorem upairsWith_length {α : Type} (a : α) (l : List α) :
    (upairsWith a l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [upairsWith, ih]

theorem upairsFrom_length_mul2 {α : Type} (l : List α) :
    2 * (upairsFrom l).length = l.length * (l.length + 1) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [upairsFrom, List.length_cons, List.length_append, upairsWith_length]
    have hmul : (as.length + 1) * (as.length + 1 + 1) =
        as.length * (as.length + 1) + 2 * (as.length + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

theorem mem_upairsWith_of_mem {α : Type} {a b : α} {l : List α} (hb : b ∈ l) :
    (a, b) ∈ upairsWith a l := by
  induction l with
  | nil => cases hb
  | cons c cs ih =>
    simp only [List.mem_cons] at hb
    simp only [upairsWith, List.mem_cons]
    rcases hb with rfl | hb
    · exact Or.inl rfl
    · exact Or.inr (ih hb)

private theorem mem_upairsFrom_of_mem {α : Type}
    (l : List α) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    (x, y) ∈ upairsFrom l ∨ (y, x) ∈ upairsFrom l := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx hy
    simp only [upairsFrom, List.cons_append, List.mem_cons, List.mem_append]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl (mem_upairsWith_of_mem hy)))
    · exact Or.inr (Or.inr (Or.inl (mem_upairsWith_of_mem hx)))
    · rcases ih hx hy with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))

theorem upair_eq_or_swap {α : Type} [DecidableEq α]
    (l : List α) {x₁ y₁ x₂ y₂ : α}
    (heq : (if (x₁, y₁) ∈ upairsFrom l then (x₁, y₁) else (y₁, x₁)) =
           (if (x₂, y₂) ∈ upairsFrom l then (x₂, y₂) else (y₂, x₂))) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  split at heq <;> split at heq <;> cases heq <;> simp

private theorem mem_upair_rep {α : Type} [DecidableEq α]
    (l : List α) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    (if (x, y) ∈ upairsFrom l then (x, y) else (y, x)) ∈ upairsFrom l := by
  split
  · assumption
  · rename_i hnot
    rcases mem_upairsFrom_of_mem l hx hy with h | h
    · exact False.elim (hnot h)
    · exact h

private theorem list_exists_dup_of_len_gt {α : Type} [DecidableEq α] {l u : List α}
    (hsub : ∀ a ∈ l, a ∈ u) (hgt : u.length < l.length) :
    ∃ i j, i < j ∧ j < l.length ∧ l[i]? = l[j]? := by
  induction l generalizing u with
  | nil => simp at hgt
  | cons a t ih =>
    by_cases hmem : a ∈ t
    · have aux : ∀ (l' : List α), a ∈ l' → ∃ j, j < l'.length ∧ l'[j]? = some a := by
        intro l' hl'
        induction l' with
        | nil => cases hl'
        | cons b bs ihb =>
          simp only [List.mem_cons] at hl'
          rcases hl' with rfl | hbs
          · exact ⟨0, by simp, rfl⟩
          · rcases ihb hbs with ⟨j, hj, heq⟩
            exact ⟨j + 1, by simp; omega, by simpa using heq⟩
      rcases aux t hmem with ⟨j, hj, heq⟩
      exact ⟨0, j + 1, by omega, by simp; omega, by simp [heq]⟩
    · have ha : a ∈ u := hsub a (by simp)
      have hsub' : ∀ b ∈ t, b ∈ u.erase a := by
        intro b hb
        have hne : b ≠ a := fun h => hmem (h ▸ hb)
        exact List.mem_erase_of_ne hne |>.mpr (hsub b (by simp [hb]))
      have her : (u.erase a).length = u.length - 1 := List.length_erase_of_mem ha
      have hgt' : (u.erase a).length < t.length := by
        simp at hgt
        have hupos : 0 < u.length := List.length_pos_of_mem ha
        omega
      rcases ih hsub' hgt' with ⟨i, j, hij, hj, heq⟩
      exact ⟨i + 1, j + 1, by omega, by simp; omega, by simpa using heq⟩

theorem rpairLe_min_no_repeat_upair {Q Sym : Type} (A : Auto Q Sym) (k : Nat) (p₀ q₀ : Q)
    {t₁ t₂ : Tree Sym} (hs : SameShape t₁ t₂) (hhs : t₁.shape.hs ≤ k)
    (he1 : evalU A t₁ = p₀) (he2 : evalU A t₂ = q₀)
    (hmin : ∀ u₁ u₂ : Tree Sym, SameShape u₁ u₂ → u₁.shape.hs ≤ k → evalU A u₁ = p₀ → evalU A u₂ = q₀ →
      t₁.shape.size ≤ u₁.shape.size)
    {p q : Path} (hvp : ValidPos t₁.shape p) (hvq : ValidPos (shapeAt t₁.shape p) q) (hne : q ≠ .here) :
    ¬ ((evalU A (subtreeAt t₁ p) = evalU A (subtreeAt t₁ (p.append q)) ∧
        evalU A (subtreeAt t₂ p) = evalU A (subtreeAt t₂ (p.append q))) ∨
       (evalU A (subtreeAt t₁ p) = evalU A (subtreeAt t₂ (p.append q)) ∧
        evalU A (subtreeAt t₂ p) = evalU A (subtreeAt t₁ (p.append q)))) := by
  have hsub_sz : (shapeAt t₁.shape (p.append q)).size < (shapeAt t₁.shape p).size :=
    shapeAt_strict_desc_size_lt t₁.shape hvp hvq hne
  have hsub_hs : (shapeAt t₁.shape (p.append q)).hs ≤ (shapeAt t₁.shape p).hs := by
    rw [shapeAt_append t₁.shape p q hvp]
    exact shapeAt_hs_le (shapeAt t₁.shape p) hvq
  have hvp₂ : ValidPos t₂.shape p := by rwa [← hs]
  have hs_pq : SameShape (subtreeAt t₁ (p.append q)) (subtreeAt t₂ (p.append q)) :=
    sameShape_subtreeAt hs
  have hrep_sz : (replaceAt t₁ p (subtreeAt t₁ (p.append q))).shape.size < t₁.shape.size := by
    rw [replaceShape_eq, shapeAt_eq]
    exact replaceShape_size_lt hvp hsub_sz
  have hrep_hs : (replaceAt t₁ p (subtreeAt t₁ (p.append q))).shape.hs ≤ k := by
    rw [replaceShape_eq, shapeAt_eq]
    exact Nat.le_trans (replaceShape_hs_le hvp hsub_hs) hhs
  have hrep_sz' : (replaceAt t₁ p (subtreeAt t₁ (p.append q))).shape.size < t₁.shape.size := hrep_sz
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · let u₁ := replaceAt t₁ p (subtreeAt t₁ (p.append q))
    let u₂ := replaceAt t₂ p (subtreeAt t₂ (p.append q))
    have hu_sh : SameShape u₁ u₂ := sameShape_replaceAt hs hs_pq
    have hu1 : evalU A u₁ = p₀ := by rw [evalU_replaceAt_congr A t₁ _ p hvp h1.symm, he1]
    have hu2 : evalU A u₂ = q₀ := by rw [evalU_replaceAt_congr A t₂ _ p hvp₂ h2.symm, he2]
    have hle := hmin u₁ u₂ hu_sh hrep_hs hu1 hu2
    exact Nat.not_lt_of_ge hle hrep_sz'
  · let u₁ := replaceAt t₁ p (subtreeAt t₂ (p.append q))
    let u₂ := replaceAt t₂ p (subtreeAt t₁ (p.append q))
    have hs_pq_sym : SameShape (subtreeAt t₂ (p.append q)) (subtreeAt t₁ (p.append q)) := hs_pq.symm
    have hu_sh : SameShape u₁ u₂ := sameShape_replaceAt hs hs_pq_sym
    have hu_hs : u₁.shape.hs ≤ k := by
      have hsh_eq : u₁.shape = (replaceAt t₁ p (subtreeAt t₁ (p.append q))).shape := by
        simp only [u₁, replaceShape_eq, hs_pq.symm]
      rw [hsh_eq]; exact hrep_hs
    have hu1 : evalU A u₁ = p₀ := by rw [evalU_replaceAt_congr A t₁ _ p hvp h1.symm, he1]
    have hu2 : evalU A u₂ = q₀ := by rw [evalU_replaceAt_congr A t₂ _ p hvp₂ h2.symm, he2]
    have hle := hmin u₁ u₂ hu_sh hu_hs hu1 hu2
    have hsh_eq : u₁.shape = (replaceAt t₁ p (subtreeAt t₁ (p.append q))).shape := by
      simp only [u₁, replaceShape_eq, hs_pq.symm]
    rw [hsh_eq] at hle
    omega

def pathPrefixes : Path → List Path
  | .here => [.here]
  | .left p => .here :: (pathPrefixes p).map Path.left
  | .right p => .here :: (pathPrefixes p).map Path.right

def pathLen : Path → Nat
  | .here => 0
  | .left p => pathLen p + 1
  | .right p => pathLen p + 1

theorem pathPrefixes_length (p : Path) : (pathPrefixes p).length = pathLen p + 1 := by
  induction p with
  | here => rfl
  | left p ih => simp [pathPrefixes, pathLen, ih]
  | right p ih => simp [pathPrefixes, pathLen, ih]

private theorem exists_longest_path (s : Shape) :
    ∃ p : Path, ValidPos s p ∧ pathLen p = s.height := by
  induction s with
  | leaf => exact ⟨.here, trivial, rfl⟩
  | node l r ihl ihr =>
    rcases ihl with ⟨pl, hvl, hll⟩
    rcases ihr with ⟨pr, hvr, hlr⟩
    by_cases h : l.height ≤ r.height
    · refine ⟨.right pr, hvr, ?_⟩
      simp [pathLen, Shape.height, hlr, Nat.max_eq_right h]; omega
    · refine ⟨.left pl, hvl, ?_⟩
      simp [pathLen, Shape.height, hll, Nat.max_eq_left (by omega : r.height ≤ l.height)]; omega

private theorem pathPrefixes_getElem_valid {s : Shape} {p : Path} (hv : ValidPos s p) :
    ∀ i, i < (pathPrefixes p).length →
      ∃ q, (pathPrefixes p)[i]? = some q ∧ ValidPos s q := by
  induction s generalizing p with
  | leaf =>
    cases p with
    | here =>
      intro i hi
      have : i = 0 := by simp [pathPrefixes] at hi; omega
      subst this; exact ⟨.here, rfl, trivial⟩
    | left _ => exact False.elim hv
    | right _ => exact False.elim hv
  | node l r ihl ihr =>
    cases p with
    | here =>
      intro i hi
      have : i = 0 := by simp [pathPrefixes] at hi; omega
      subst this; exact ⟨.here, rfl, trivial⟩
    | left p =>
      intro i hi
      cases i with
      | zero => exact ⟨.here, rfl, trivial⟩
      | succ i =>
        simp only [pathPrefixes, List.length_cons, List.length_map] at hi
        rcases ihl hv i (by omega) with ⟨q, hq, hvq⟩
        refine ⟨.left q, ?_, hvq⟩
        simp [pathPrefixes, List.getElem?_map, hq]
    | right p =>
      intro i hi
      cases i with
      | zero => exact ⟨.here, rfl, trivial⟩
      | succ i =>
        simp only [pathPrefixes, List.length_cons, List.length_map] at hi
        rcases ihr hv i (by omega) with ⟨q, hq, hvq⟩
        refine ⟨.right q, ?_, hvq⟩
        simp [pathPrefixes, List.getElem?_map, hq]

private theorem pathPrefixes_strict_desc {p : Path} :
    ∀ (i j : Nat) (q₁ q₂ : Path), i < j →
      (pathPrefixes p)[i]? = some q₁ →
      (pathPrefixes p)[j]? = some q₂ →
      ∃ d : Path, d ≠ .here ∧ q₂ = q₁.append d := by
  induction p with
  | here =>
    intro i j q₁ q₂ hij h1 h2
    cases j with
    | zero => omega
    | succ j' => simp [pathPrefixes] at h2
  | left p ih =>
    intro i j q₁ q₂ hij h1 h2
    cases i with
    | zero =>
      simp [pathPrefixes] at h1
      subst h1
      cases j with
      | zero => omega
      | succ j' =>
        simp [pathPrefixes, List.getElem?_map] at h2
        rcases h2 with ⟨r, _, rfl⟩
        refine ⟨.left r, ?_, rfl⟩
        intro h; cases h
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp [pathPrefixes, List.getElem?_map] at h1 h2
        rcases h1 with ⟨r₁, hr₁, rfl⟩
        rcases h2 with ⟨r₂, hr₂, rfl⟩
        rcases ih i' j' r₁ r₂ (by omega) hr₁ hr₂ with ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl⟩
  | right p ih =>
    intro i j q₁ q₂ hij h1 h2
    cases i with
    | zero =>
      simp [pathPrefixes] at h1
      subst h1
      cases j with
      | zero => omega
      | succ j' =>
        simp [pathPrefixes, List.getElem?_map] at h2
        rcases h2 with ⟨r, _, rfl⟩
        refine ⟨.right r, ?_, rfl⟩
        intro h; cases h
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp [pathPrefixes, List.getElem?_map] at h1 h2
        rcases h1 with ⟨r₁, hr₁, rfl⟩
        rcases h2 with ⟨r₂, hr₂, rfl⟩
        rcases ih i' j' r₁ r₂ (by omega) hr₁ hr₂ with ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl⟩

private theorem validPos_of_append {s : Shape} {p d : Path}
    (hv : ValidPos s (p.append d)) : ValidPos s p ∧ ValidPos (shapeAt s p) d := by
  induction s generalizing p with
  | leaf =>
    cases p with
    | here => exact ⟨trivial, hv⟩
    | left _ => exact False.elim hv
    | right _ => exact False.elim hv
  | node l r ihl ihr =>
    cases p with
    | here => exact ⟨trivial, hv⟩
    | left p => exact ihl hv
    | right p => exact ihr hv

theorem rpairLe_min_height_bound {Q Sym : Type} [DecidableEq Q]
    (states : List Q) (hcomplete : ∀ q : Q, q ∈ states)
    (A : Auto Q Sym) (k : Nat) (p₀ q₀ : Q)
    {t₁ t₂ : Tree Sym} (hs : SameShape t₁ t₂) (hhs : t₁.shape.hs ≤ k)
    (he1 : evalU A t₁ = p₀) (he2 : evalU A t₂ = q₀)
    (hmin : ∀ u₁ u₂ : Tree Sym, SameShape u₁ u₂ → u₁.shape.hs ≤ k → evalU A u₁ = p₀ → evalU A u₂ = q₀ →
      t₁.shape.size ≤ u₁.shape.size) :
    t₁.shape.height + 1 ≤ (upairsFrom states).length := by
  rcases exists_longest_path t₁.shape with ⟨p, hvp, hplen⟩
  let prefs := pathPrefixes p
  let rep : Path → Q × Q := fun r =>
    let x := evalU A (subtreeAt t₁ r)
    let y := evalU A (subtreeAt t₂ r)
    if (x, y) ∈ upairsFrom states then (x, y) else (y, x)
  let seq := prefs.map rep
  exact Nat.le_of_not_lt fun hgt => by
    have hgt' : (upairsFrom states).length < seq.length := by
      simp only [seq, List.length_map, prefs, pathPrefixes_length, hplen]
      omega
    have hsub : ∀ a ∈ seq, a ∈ upairsFrom states := by
      intro a ha
      simp only [seq, List.mem_map] at ha
      rcases ha with ⟨r, _, rfl⟩
      exact mem_upair_rep states (hcomplete _) (hcomplete _)
    rcases list_exists_dup_of_len_gt hsub hgt' with ⟨i, j, hij, hj, hdup⟩
    simp only [seq, List.length_map] at hj
    have hi : i < prefs.length := by omega
    rcases pathPrefixes_getElem_valid hvp i hi with ⟨r₁, hr₁, hvr₁⟩
    rcases pathPrefixes_getElem_valid hvp j hj with ⟨r₂, hr₂, hvr₂⟩
    simp only [seq, List.getElem?_map, prefs, hr₁, hr₂, Option.map_some, Option.some.injEq] at hdup
    rcases pathPrefixes_strict_desc i j r₁ r₂ hij hr₁ hr₂ with ⟨d, hdne, hr2eq⟩
    subst hr2eq
    have hvd : ValidPos (shapeAt t₁.shape r₁) d := (validPos_of_append hvr₂).2
    have hdup' : rep r₁ = rep (r₁.append d) := by simpa using hdup
    have heqs := upair_eq_or_swap states hdup'
    exact rpairLe_min_no_repeat_upair A k p₀ q₀ hs hhs he1 he2 hmin hvr₁ hvd hdne heqs

theorem rpairLe_min_witness_size_le_pascal {Q Sym : Type} [DecidableEq Q]
    (states : List Q) (hcomplete : ∀ q : Q, q ∈ states)
    (A : Auto Q Sym) (k : Nat) (p₀ q₀ : Q) (hr : RPairLe A k p₀ q₀) :
    ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ t₁.shape.hs ≤ k ∧
      evalU A t₁ = p₀ ∧ evalU A t₂ = q₀ ∧
      t₁.shape.size + 1 ≤ 2 * pascalSum (states.length * (states.length + 1) / 2 - 1) k := by
  rcases rpairLe_exists_min_witness A k p₀ q₀ hr with ⟨t₁, t₂, hs, hhs, he1, he2, hmin⟩
  have hht := rpairLe_min_height_bound states hcomplete A k p₀ q₀ hs hhs he1 he2 hmin
  have hup := upairsFrom_length_mul2 states
  have hht' : t₁.shape.height ≤ states.length * (states.length + 1) / 2 - 1 := by omega
  have hsz := size_le_pascal t₁.shape
  have hmono1 := pascalSum_mono_left hht' t₁.shape.hs
  have hmono2 := pascalSum_mono_right (states.length * (states.length + 1) / 2 - 1) hhs
  exact ⟨t₁, t₂, hs, hhs, he1, he2, by omega⟩

/-! ## Coprime helpers (self-contained, Std only) -/

def Coprime (m n : Nat) : Prop :=
  ∀ d, d ∣ m → d ∣ n → d = 1

private theorem bezout_aux : ∀ s a b : Nat, a + b ≤ s →
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  have aux_le : ∀ s a b : Nat, a ≤ b → a + b ≤ s →
      ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
    intro s
    induction s with
    | zero =>
      intro a b _ hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      exact ⟨0, 0, by decide⟩
    | succ s ih =>
      intro a b hle hab
      cases a with
      | zero => exact ⟨0, 1, by simp [Nat.gcd_zero_left]⟩
      | succ a' =>
        have hmod_lt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (by omega)
        have hsum : b % (a' + 1) + (a' + 1) ≤ s := by omega
        rcases ih (b % (a' + 1)) (a' + 1) (Nat.le_of_lt hmod_lt) hsum with ⟨x, y, hxy⟩
        have hgcd : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) := Nat.gcd_rec (a' + 1) b
        rw [hgcd]
        have hdiv : b = (a' + 1) * (b / (a' + 1)) + b % (a' + 1) := (Nat.div_add_mod b (a' + 1)).symm
        refine ⟨y - ((b / (a' + 1) : Nat) : Int) * x, x, ?_⟩
        have hdivI : (b : Int) = ((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) +
            ((b % (a' + 1) : Nat) : Int) := by exact_mod_cast hdiv
        have h1 : ((a' + 1 : Nat) : Int) * (((b / (a' + 1) : Nat) : Int) * x) =
                  (((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int)) * x :=
          (Int.mul_assoc _ _ _).symm
        have heq : ((a' + 1 : Nat) : Int) * (y - ((b / (a' + 1) : Nat) : Int) * x) + (b : Int) * x =
                   ((b % (a' + 1) : Nat) : Int) * x + ((a' + 1 : Nat) : Int) * y := by
          rw [hdivI, Int.mul_sub, Int.add_mul, h1]
          omega
        rw [heq, hxy]
  intro s a b hab
  by_cases hle : a ≤ b
  · exact aux_le s a b hle hab
  · rcases aux_le s b a (by omega) (by omega) with ⟨x, y, hxy⟩
    refine ⟨y, x, ?_⟩
    rw [Nat.gcd_comm]
    omega

theorem coprime_mul_dvd {m n h : Nat} (hc : Coprime m n) (hm : m ∣ h) (hn : n ∣ h) :
    m * n ∣ h := by
  by_cases hmn0 : m * n = 0
  · rcases Nat.mul_eq_zero.mp hmn0 with rfl | rfl
    · simp at hm; subst hm; exact ⟨0, by simp⟩
    · simp at hn; subst hn; exact ⟨0, by simp⟩
  have hg : Nat.gcd m n = 1 := hc (Nat.gcd m n) (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)
  rcases bezout_aux (m + n) m n (Nat.le_refl _) with ⟨x, y, hxy⟩
  rw [hg] at hxy
  have hxy1 : (m : Int) * x + (n : Int) * y = 1 := by simpa using hxy
  rcases hm with ⟨k₁, hk₁⟩
  rcases hn with ⟨k₂, hk₂⟩
  have hid : (h : Int) = ((m * n : Nat) : Int) * ((k₂ : Int) * x + (k₁ : Int) * y) := by
    have hm1 : (h : Int) = (m : Int) * (k₁ : Int) := by exact_mod_cast hk₁
    have hn1 : (h : Int) = (n : Int) * (k₂ : Int) := by exact_mod_cast hk₂
    have hmul : (m : Int) * x * (h : Int) + (n : Int) * y * (h : Int) = (h : Int) := by
      rw [← Int.add_mul, hxy1, Int.one_mul]
    rw [← hmul]
    conv => lhs; arg 1; arg 2; rw [hn1]
    conv => lhs; arg 2; arg 2; rw [hm1]
    have hmn : ((m * n : Nat) : Int) = (m : Int) * (n : Int) := by exact_mod_cast rfl
    rw [hmn, Int.mul_add]
    have t1 : (m : Int) * x * ((n : Int) * (k₂ : Int)) =
              (m : Int) * (n : Int) * ((k₂ : Int) * x) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t2 : (n : Int) * y * ((m : Int) * (k₁ : Int)) =
              (m : Int) * (n : Int) * ((k₁ : Int) * y) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [t1, t2]
  have hnonneg : (0 : Int) ≤ (k₂ : Int) * x + (k₁ : Int) * y := by
    let q : Int := (k₂ : Int) * x + (k₁ : Int) * y
    change 0 ≤ q
    change (h : Int) = ((m * n : Nat) : Int) * q at hid
    by_cases hlt : q < 0
    · exfalso
      have hqneg : q ≤ -1 := by omega
      have hpos : (0 : Int) < ((m * n : Nat) : Int) := by exact_mod_cast Nat.pos_of_ne_zero hmn0
      have hprod : ((m * n : Nat) : Int) * q ≤ ((m * n : Nat) : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hqneg (Int.le_of_lt hpos)
      have hh0 : (0 : Int) ≤ (h : Int) := Int.ofNat_nonneg h
      omega
    · omega
  let q : Int := (k₂ : Int) * x + (k₁ : Int) * y
  refine ⟨q.toNat, ?_⟩
  have hqeq : (q.toNat : Int) = q := Int.toNat_of_nonneg hnonneg
  have hfin : (h : Int) = ((m * n * q.toNat : Nat) : Int) := by
    change (h : Int) = ((m * n : Nat) : Int) * q at hid
    rw [hid, ← hqeq]
    exact (Int.natCast_mul (m * n) q.toNat).symm
  exact Int.ofNat.inj hfin

/-! ## CoprimePascal(m, n, k) matching lower bound construction -/

inductive CPState (m n k : Nat) where
  | stA (i : Fin m) (c : Fin (k + 1)) : CPState m n k
  | stB (j : Fin n) (c : Fin (k + 1)) : CPState m n k
  | dead : CPState m n k
  deriving DecidableEq

inductive CPSym (m n k : Nat) where
  | symA (i : Fin m) (c : Fin (k + 1)) : CPSym m n k
  | symB (j : Fin n) (c : Fin (k + 1)) : CPSym m n k
  | symD : CPSym m n k
  deriving DecidableEq

def cpLeaf {m n k : Nat} : CPSym m n k → CPState m n k
  | .symA i c =>
    if c.val = 0 then .stA i c
    else if i.val = 0 then .stA i c
    else .dead
  | .symB j c =>
    if c.val = 0 then .stB j c
    else if j.val = 0 then .stB j c
    else .dead
  | .symD => .dead

def cpInt {m n k : Nat} (hm : 0 < m) (hn : 0 < n) :
    CPState m n k → CPState m n k → CPSym m n k → CPState m n k
  | .stA i₁ c₁, .stA i₂ c₂, _ =>
    if i₁.val = i₂.val ∧ c₁.val = c₂.val + 1 then
      .stA ⟨(i₁.val + 1) % m, Nat.mod_lt _ hm⟩ c₁
    else .dead
  | .stB j₁ c₁, .stB j₂ c₂, _ =>
    if j₁.val = j₂.val ∧ c₁.val = c₂.val + 1 then
      .stB ⟨(j₁.val + 1) % n, Nat.mod_lt _ hn⟩ c₁
    else .dead
  | _, _, _ => .dead

def coprimePascalAuto (m n k : Nat) (hm : 0 < m) (hn : 0 < n) :
    Auto (CPState m n k) (CPSym m n k) where
  leafU := cpLeaf
  intU := cpInt hm hn

def cpStateList (m n k : Nat) : List (CPState m n k) :=
  (List.finRange m).flatMap (fun i => (List.finRange (k + 1)).map (CPState.stA i)) ++
  (List.finRange n).flatMap (fun j => (List.finRange (k + 1)).map (CPState.stB j)) ++
  [.dead]

theorem cpStateList_length (m n k : Nat) :
    (cpStateList m n k).length = (m + n) * (k + 1) + 1 := by
  have hmap : ∀ {α β : Type} (l : List α) (f : α → List β) (c : Nat),
      (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c := by
    intro α β l f c h
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [h a (by simp), ih (fun b hb => h b (by simp [hb])), Nat.add_mul, Nat.one_mul]
      omega
  simp only [cpStateList, List.length_append, List.length_singleton]
  rw [hmap (List.finRange m) _ (k + 1) (fun _ _ => by simp),
      hmap (List.finRange n) _ (k + 1) (fun _ _ => by simp)]
  simp [Nat.add_mul]

def DepthOrRight : Nat → Nat → Shape → Prop
  | 0, _, _ => True
  | _, 0, _ => True
  | _ + 1, _ + 1, .leaf => False
  | d + 1, k + 1, .node l r => DepthOrRight d (k + 1) l ∧ DepthOrRight d k r

theorem depthOrRight_leaves_ge_pascal : ∀ d k s, DepthOrRight d k s →
    pascalSum d k ≤ s.leaves
  | 0, _, s, _ => by simpa [pascalSum] using shape_leaves_pos s
  | _ + 1, 0, s, _ => by simpa [pascalSum] using shape_leaves_pos s
  | _ + 1, _ + 1, .leaf, h => False.elim h
  | d + 1, k + 1, .node l r, ⟨hl, hr⟩ => by
    simp only [pascalSum, Shape.leaves]
    have h1 := depthOrRight_leaves_ge_pascal d (k + 1) l hl
    have h2 := depthOrRight_leaves_ge_pascal d k r hr
    omega

private theorem mod_add_one_pred {m i i' d : Nat} (hi : (i' + 1) % m = i)
    (hd : (d + i + 1) % m = 0) : (d + 1 + i' + 1) % m = 0 := by
  have h1 : (d + 1 + i' + 1) % m = (d + 1 + ((i' + 1) % m)) % m := by
    rw [show d + 1 + i' + 1 = (d + 1) + (i' + 1) by omega]
    rw [Nat.add_mod, Nat.add_mod (d + 1) ((i' + 1) % m), Nat.mod_mod]
  rw [h1, hi, show d + 1 + i = d + i + 1 by omega, hd]

theorem coprimePascal_depth_congruence {m n k : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hc : Coprime m n) :
    ∀ (t₁ t₂ : Tree (CPSym m n k)) (d D : Nat) (i : Fin m) (j : Fin n) (c : Fin (k + 1)),
      SameShape t₁ t₂ →
      evalU (coprimePascalAuto m n k (by omega) (by omega)) t₁ = .stA i c →
      evalU (coprimePascalAuto m n k (by omega) (by omega)) t₂ = .stB j c →
      d + D = m * n - 1 →
      (d + i.val + 1) % m = 0 →
      (d + j.val + 1) % n = 0 →
      DepthOrRight D c.val t₁.shape := by
  intro t₁
  induction t₁ with
  | leaf x₁ =>
    intro t₂ d D i j c hs he1 he2 hsum hmodm hmodn
    cases t₂ with
    | node _ _ _ => cases hs
    | leaf x₂ =>
      cases D with
      | zero => simp [DepthOrRight]
      | succ D' =>
        cases hcval : c.val with
        | zero => simp [DepthOrRight, hcval]
        | succ c' =>
          have hi0 : i.val = 0 := by
            simp only [evalU, coprimePascalAuto, cpLeaf] at he1
            cases x₁ with
            | symD => cases he1
            | symB jb cb =>
              by_cases hc0 : cb.val = 0
              · simp [hc0] at he1
              · simp only [hc0, ↓reduceIte] at he1
                split at he1 <;> cases he1
            | symA ia ca =>
              by_cases hc0 : ca.val = 0
              · simp [hc0] at he1; cases he1; omega
              · simp only [hc0, ↓reduceIte] at he1
                by_cases hia : ia.val = 0
                · simp [hia] at he1; rcases he1 with ⟨hi', _⟩; rw [← hi']; exact hia
                · simp [hia] at he1
          have hj0 : j.val = 0 := by
            simp only [evalU, coprimePascalAuto, cpLeaf] at he2
            cases x₂ with
            | symD => cases he2
            | symA ia ca =>
              by_cases hc0 : ca.val = 0
              · simp [hc0] at he2
              · simp only [hc0, ↓reduceIte] at he2
                split at he2 <;> cases he2
            | symB jb cb =>
              by_cases hc0 : cb.val = 0
              · simp [hc0] at he2; cases he2; omega
              · simp only [hc0, ↓reduceIte] at he2
                by_cases hjb : jb.val = 0
                · simp [hjb] at he2; rcases he2 with ⟨hj', _⟩; rw [← hj']; exact hjb
                · simp [hjb] at he2
          rw [hi0] at hmodm; rw [hj0] at hmodn
          have hdm : m ∣ (d + 1) := Nat.dvd_of_mod_eq_zero (by simpa using hmodm)
          have hdn : n ∣ (d + 1) := Nat.dvd_of_mod_eq_zero (by simpa using hmodn)
          have hdmn : m * n ∣ (d + 1) := coprime_mul_dvd hc hdm hdn
          have hge : m * n ≤ d + 1 := Nat.le_of_dvd (by omega) hdmn
          omega
  | node x₁ l₁ r₁ ihl ihr =>
    intro t₂ d D i j c hs he1 he2 hsum hmodm hmodn
    cases t₂ with
    | leaf _ => cases hs
    | node x₂ l₂ r₂ =>
      simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
      cases D with
      | zero => simp [DepthOrRight]
      | succ D' =>
        cases hcval : c.val with
        | zero => simp [DepthOrRight, hcval]
        | succ c' =>
          simp only [evalU, coprimePascalAuto, cpInt] at he1 he2
          have hA : ∃ (i₁ : Fin m) (i₂ : Fin m) (ca₁ ca₂ : Fin (k + 1)),
              evalU (coprimePascalAuto m n k (by omega) (by omega)) l₁ = .stA i₁ ca₁ ∧
              evalU (coprimePascalAuto m n k (by omega) (by omega)) r₁ = .stA i₂ ca₂ ∧
              i₁.val = i₂.val ∧ ca₁.val = ca₂.val + 1 ∧ ca₁ = c ∧ (i₁.val + 1) % m = i.val := by
            cases h1l : evalU (coprimePascalAuto m n k (by omega) (by omega)) l₁ with
            | dead =>
              simp only [evalU, coprimePascalAuto] at h1l
              simp [h1l, cpInt] at he1
            | stB jb cb =>
              cases h1r : evalU (coprimePascalAuto m n k (by omega) (by omega)) r₁ <;>
              (simp only [evalU, coprimePascalAuto] at h1l h1r;
               simp [h1l, h1r] at he1;
               try (split at he1 <;> cases he1))
            | stA i₁ ca₁ =>
              cases h1r : evalU (coprimePascalAuto m n k (by omega) (by omega)) r₁ with
              | dead => simp only [evalU, coprimePascalAuto] at h1l h1r; simp [h1l, h1r] at he1
              | stB _ _ => simp only [evalU, coprimePascalAuto] at h1l h1r; simp [h1l, h1r] at he1
              | stA i₂ ca₂ =>
                simp only [evalU, coprimePascalAuto] at h1l h1r
                simp only [h1l, h1r] at he1
                split at he1
                · rename_i hcond
                  injection he1 with h1 h2
                  exact ⟨i₁, i₂, ca₁, ca₂, rfl, rfl, hcond.1, hcond.2, h2, congrArg Fin.val h1⟩
                · cases he1
          have hB : ∃ (j₁ : Fin n) (j₂ : Fin n) (cb₁ cb₂ : Fin (k + 1)),
              evalU (coprimePascalAuto m n k (by omega) (by omega)) l₂ = .stB j₁ cb₁ ∧
              evalU (coprimePascalAuto m n k (by omega) (by omega)) r₂ = .stB j₂ cb₂ ∧
              j₁.val = j₂.val ∧ cb₁.val = cb₂.val + 1 ∧ cb₁ = c ∧ (j₁.val + 1) % n = j.val := by
            cases h2l : evalU (coprimePascalAuto m n k (by omega) (by omega)) l₂ with
            | dead =>
              simp only [evalU, coprimePascalAuto] at h2l
              simp [h2l, cpInt] at he2
            | stA ia ca =>
              cases h2r : evalU (coprimePascalAuto m n k (by omega) (by omega)) r₂ <;>
              (simp only [evalU, coprimePascalAuto] at h2l h2r;
               simp [h2l, h2r] at he2;
               try (split at he2 <;> cases he2))
            | stB j₁ cb₁ =>
              cases h2r : evalU (coprimePascalAuto m n k (by omega) (by omega)) r₂ with
              | dead => simp only [evalU, coprimePascalAuto] at h2l h2r; simp [h2l, h2r] at he2
              | stA _ _ => simp only [evalU, coprimePascalAuto] at h2l h2r; simp [h2l, h2r] at he2
              | stB j₂ cb₂ =>
                simp only [evalU, coprimePascalAuto] at h2l h2r
                simp only [h2l, h2r] at he2
                split at he2
                · rename_i hcond
                  injection he2 with h1 h2
                  exact ⟨j₁, j₂, cb₁, cb₂, rfl, rfl, hcond.1, hcond.2, h2, congrArg Fin.val h1⟩
                · cases he2
          rcases hA with ⟨i₁, i₂, ca₁, ca₂, hl1, hr1, hieq, hceqA, hca1, himod⟩
          rcases hB with ⟨j₁, j₂, cb₁, cb₂, hl2, hr2, hjeq, hceqB, hcb1, hjmod⟩
          have hca1v : ca₁.val = c' + 1 := by rw [hca1, hcval]
          have hca2v : ca₂.val = c' := by omega
          have hcb1v : cb₁.val = c' + 1 := by rw [hcb1, hcval]
          have hcb2v : cb₂.val = c' := by omega
          have hceql : ca₁ = cb₁ := by rw [hca1, hcb1]
          have hceqr : ca₂ = cb₂ := Fin.ext (by omega)
          rw [hceql] at hl1
          rw [hceqr] at hr1
          have hmodm' := mod_add_one_pred himod hmodm
          have hmodn' := mod_add_one_pred hjmod hmodn
          have hsum' : d + 1 + D' = m * n - 1 := by omega
          have hL := ihl l₂ (d + 1) D' i₁ j₁ cb₁ hs.1 hl1 hl2 hsum' hmodm' hmodn'
          have himod2 : (i₂.val + 1) % m = i.val := by rwa [← hieq]
          have hjmod2 : (j₂.val + 1) % n = j.val := by rwa [← hjeq]
          have hmodm2 := mod_add_one_pred himod2 hmodm
          have hmodn2 := mod_add_one_pred hjmod2 hmodn
          have hR := ihr r₂ (d + 1) D' i₂ j₂ cb₂ hs.2 hr1 hr2 hsum' hmodm2 hmodn2
          simp only [DepthOrRight, Tree.shape]
          rw [hcb1v] at hL
          rw [hcb2v] at hR
          exact ⟨hL, hR⟩

theorem coprimePascal_min_leaves_and_size {m n k : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hc : Coprime m n)
    {t₁ t₂ : Tree (CPSym m n k)} (hs : SameShape t₁ t₂)
    (he1 : evalU (coprimePascalAuto m n k (by omega) (by omega)) t₁ =
           .stA ⟨m - 1, by omega⟩ ⟨k, by omega⟩)
    (he2 : evalU (coprimePascalAuto m n k (by omega) (by omega)) t₂ =
           .stB ⟨n - 1, by omega⟩ ⟨k, by omega⟩) :
    pascalSum (m * n - 1) k ≤ t₁.shape.leaves ∧
    2 * pascalSum (m * n - 1) k ≤ t₁.shape.size + 1 := by
  have hmodm : (0 + (m - 1) + 1) % m = 0 := by
    rw [show 0 + (m - 1) + 1 = m by omega, Nat.mod_self]
  have hmodn : (0 + (n - 1) + 1) % n = 0 := by
    rw [show 0 + (n - 1) + 1 = n by omega, Nat.mod_self]
  have hdor := coprimePascal_depth_congruence hm hn hc t₁ t₂ 0 (m * n - 1)
    ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ ⟨k, by omega⟩ hs he1 he2 (by omega) hmodm hmodn
  have hlv := depthOrRight_leaves_ge_pascal (m * n - 1) k t₁.shape hdor
  refine ⟨hlv, ?_⟩
  rw [size_add_one_eq_two_leaves]
  omega

/-! ## Explicit Pascal tree labelings achieving the exact lower bound -/

def labelA (m n k : Nat) (hm : 0 < m) : Nat → Nat → Fin m → Fin (k + 1) → Tree (CPSym m n k)
  | 0, _, i, c => .leaf (.symA i c)
  | _, 0, i, c => .leaf (.symA i c)
  | d + 1, r + 1, i, c =>
    let ip : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
    let cp : Fin (k + 1) := ⟨c.val - 1, by omega⟩
    .node .symD (labelA m n k hm d (r + 1) ip c) (labelA m n k hm d r ip cp)

def labelB (m n k : Nat) (hn : 0 < n) : Nat → Nat → Fin n → Fin (k + 1) → Tree (CPSym m n k)
  | 0, _, j, c => .leaf (.symB j c)
  | _, 0, j, c => .leaf (.symB j c)
  | d + 1, r + 1, j, c =>
    let jp : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
    let cp : Fin (k + 1) := ⟨c.val - 1, by omega⟩
    .node .symD (labelB m n k hn d (r + 1) jp c) (labelB m n k hn d r jp cp)

theorem labelA_shape {m n k : Nat} (hm : 0 < m) (d r : Nat) (i : Fin m) (c : Fin (k + 1)) :
    (labelA m n k hm d r i c).shape = pascalTree d r := by
  induction d generalizing r i c with
  | zero => simp [labelA, pascalTree, Tree.shape]
  | succ d ih =>
    cases r with
    | zero => simp [labelA, pascalTree, Tree.shape]
    | succ r => simp [labelA, pascalTree, Tree.shape, ih]

theorem labelB_shape {m n k : Nat} (hn : 0 < n) (d r : Nat) (j : Fin n) (c : Fin (k + 1)) :
    (labelB m n k hn d r j c).shape = pascalTree d r := by
  induction d generalizing r j c with
  | zero => simp [labelB, pascalTree, Tree.shape]
  | succ d ih =>
    cases r with
    | zero => simp [labelB, pascalTree, Tree.shape]
    | succ r => simp [labelB, pascalTree, Tree.shape, ih]

private theorem mod_pred_succ {m : Nat} (i : Fin m) :
    ((i.val + m - 1) % m + 1) % m = i.val := by
  have hi := i.isLt
  have h1 : ((i.val + m - 1) % m + 1) % m = (i.val + m - 1 + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, show i.val + m - 1 + 1 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem evalU_labelA_exact {m n k : Nat} (hm : 0 < m) (hn : 0 < n) :
    ∀ (d : Nat) (i : Fin m) (c : Fin (k + 1)),
      (c.val ≠ 0 → i.val = d % m) →
      evalU (coprimePascalAuto m n k hm hn) (labelA m n k hm d c.val i c) = .stA i c := by
  intro d
  induction d with
  | zero =>
    intro i c hmod
    simp only [labelA, evalU, coprimePascalAuto, cpLeaf]
    by_cases hc0 : c.val = 0
    · simp [hc0]
    · have hi0 : i.val = 0 := by simpa using hmod hc0
      simp [hc0, hi0]
  | succ d ih =>
    intro i c hmod
    cases hcval : c.val with
    | zero => simp [labelA, hcval, evalU, coprimePascalAuto, cpLeaf]
    | succ c' =>
      simp only [labelA, evalU, coprimePascalAuto, cpInt]
      have hpred_mod : (i.val + m - 1) % m = d % m := by
        have hi : i.val = (d + 1) % m := hmod (by omega)
        rw [hi]
        have h1 : ((d + 1) % m + m - 1) % m = (d + 1 + m - 1) % m := by
          have hle : (d + 1) % m + m - 1 = (d + 1) % m + (m - 1) := by omega
          rw [hle, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1, show d + 1 + m - 1 = d + m by omega, Nat.add_mod_right]
      let ip : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
      let cp : Fin (k + 1) := ⟨c', by omega⟩
      have hL := ih ip c (fun _ => hpred_mod)
      have hR := ih ip cp (fun _ => hpred_mod)
      have hcp : (⟨c.val - 1, by omega⟩ : Fin (k + 1)) = cp := Fin.ext (by dsimp [cp]; omega)
      have hL' : evalU (coprimePascalAuto m n k hm hn)
          (labelA m n k hm d (c' + 1) ip c) = .stA ip c := by
        rw [← hcval]; exact hL
      have hR' : evalU (coprimePascalAuto m n k hm hn)
          (labelA m n k hm d c' ip ⟨c.val - 1, by omega⟩) = .stA ip cp := by
        rw [hcp]; simpa [cp] using hR
      change cpInt hm hn
        (evalU (coprimePascalAuto m n k hm hn) (labelA m n k hm d (c' + 1) ip c))
        (evalU (coprimePascalAuto m n k hm hn) (labelA m n k hm d c' ip ⟨c.val - 1, by omega⟩))
        .symD = .stA i c
      rw [hL', hR']
      simp only [cpInt, true_and, hcval, cp, ↓reduceIte]
      have hps : (ip.val + 1) % m = i.val := mod_pred_succ i
      simp only [hps, Fin.eta]

theorem evalU_labelB_exact {m n k : Nat} (hm : 0 < m) (hn : 0 < n) :
    ∀ (d : Nat) (j : Fin n) (c : Fin (k + 1)),
      (c.val ≠ 0 → j.val = d % n) →
      evalU (coprimePascalAuto m n k hm hn) (labelB m n k hn d c.val j c) = .stB j c := by
  intro d
  induction d with
  | zero =>
    intro j c hmod
    simp only [labelB, evalU, coprimePascalAuto, cpLeaf]
    by_cases hc0 : c.val = 0
    · simp [hc0]
    · have hj0 : j.val = 0 := by simpa using hmod hc0
      simp [hc0, hj0]
  | succ d ih =>
    intro j c hmod
    cases hcval : c.val with
    | zero => simp [labelB, hcval, evalU, coprimePascalAuto, cpLeaf]
    | succ c' =>
      simp only [labelB, evalU, coprimePascalAuto, cpInt]
      have hpred_mod : (j.val + n - 1) % n = d % n := by
        have hj : j.val = (d + 1) % n := hmod (by omega)
        rw [hj]
        have h1 : ((d + 1) % n + n - 1) % n = (d + 1 + n - 1) % n := by
          have hle : (d + 1) % n + n - 1 = (d + 1) % n + (n - 1) := by omega
          rw [hle, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1, show d + 1 + n - 1 = d + n by omega, Nat.add_mod_right]
      let jp : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
      let cp : Fin (k + 1) := ⟨c', by omega⟩
      have hL := ih jp c (fun _ => hpred_mod)
      have hR := ih jp cp (fun _ => hpred_mod)
      have hcp : (⟨c.val - 1, by omega⟩ : Fin (k + 1)) = cp := Fin.ext (by dsimp [cp]; omega)
      have hL' : evalU (coprimePascalAuto m n k hm hn)
          (labelB m n k hn d (c' + 1) jp c) = .stB jp c := by
        rw [← hcval]; exact hL
      have hR' : evalU (coprimePascalAuto m n k hm hn)
          (labelB m n k hn d c' jp ⟨c.val - 1, by omega⟩) = .stB jp cp := by
        rw [hcp]; simpa [cp] using hR
      change cpInt hm hn
        (evalU (coprimePascalAuto m n k hm hn) (labelB m n k hn d (c' + 1) jp c))
        (evalU (coprimePascalAuto m n k hm hn) (labelB m n k hn d c' jp ⟨c.val - 1, by omega⟩))
        .symD = .stB j c
      rw [hL', hR']
      simp only [cpInt, true_and, hcval, cp, ↓reduceIte]
      have hps : (jp.val + 1) % n = j.val := mod_pred_succ j
      simp only [hps, Fin.eta]

theorem coprimePascal_pascalTree_achieves {m n k : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let t₁ := labelA m n k (by omega) (m * n - 1) k ⟨m - 1, by omega⟩ ⟨k, by omega⟩
    let t₂ := labelB m n k (by omega) (m * n - 1) k ⟨n - 1, by omega⟩ ⟨k, by omega⟩
    SameShape t₁ t₂ ∧
    t₁.shape = pascalTree (m * n - 1) k ∧
    t₁.shape.hs = Nat.min (m * n - 1) k ∧
    t₁.shape.hs ≤ k ∧
    t₁.shape.leaves = pascalSum (m * n - 1) k ∧
    t₁.shape.size + 1 = 2 * pascalSum (m * n - 1) k ∧
    evalU (coprimePascalAuto m n k (by omega) (by omega)) t₁ =
      .stA ⟨m - 1, by omega⟩ ⟨k, by omega⟩ ∧
    evalU (coprimePascalAuto m n k (by omega) (by omega)) t₂ =
      .stB ⟨n - 1, by omega⟩ ⟨k, by omega⟩ := by
  have hm1 : m - 1 = (m * n - 1) % m := by
    have hmn : m * n = m * (n - 1) + m := by
      have : n = (n - 1) + 1 := by omega
      conv => lhs; arg 2; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    have hsub : m * n - 1 = m * (n - 1) + (m - 1) := by omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  have hn1 : n - 1 = (m * n - 1) % n := by
    have hmn : m * n = n * (m - 1) + n := by
      have : m = (m - 1) + 1 := by omega
      conv => lhs; arg 1; rw [this]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have hsub : m * n - 1 = n * (m - 1) + (n - 1) := by omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  dsimp only
  have hshA := labelA_shape (m := m) (n := n) (k := k) (by omega) (m * n - 1) k
    ⟨m - 1, by omega⟩ ⟨k, by omega⟩
  have hshB := labelB_shape (m := m) (n := n) (k := k) (by omega) (m * n - 1) k
    ⟨n - 1, by omega⟩ ⟨k, by omega⟩
  have hsame : SameShape
      (labelA m n k (by omega) (m * n - 1) k ⟨m - 1, by omega⟩ ⟨k, by omega⟩)
      (labelB m n k (by omega) (m * n - 1) k ⟨n - 1, by omega⟩ ⟨k, by omega⟩) := by
    unfold SameShape; rw [hshA, hshB]
  have heA := evalU_labelA_exact (m := m) (n := n) (k := k) (by omega) (by omega)
    (m * n - 1) ⟨m - 1, by omega⟩ ⟨k, by omega⟩ (fun _ => hm1)
  have heB := evalU_labelB_exact (m := m) (n := n) (k := k) (by omega) (by omega)
    (m * n - 1) ⟨n - 1, by omega⟩ ⟨k, by omega⟩ (fun _ => hn1)
  refine ⟨hsame, hshA, ?_, ?_, ?_, ?_, heA, heB⟩
  · rw [hshA, pascalTree_hs]
  · rw [hshA, pascalTree_hs]; exact Nat.min_le_right _ _
  · rw [hshA, pascalTree_leaves]
  · rw [hshA, pascalTree_size]

#print axioms BoundedWitness.pascalTree_leaves
#print axioms BoundedWitness.pascalTree_hs
#print axioms BoundedWitness.leaves_le_pascal
#print axioms BoundedWitness.size_le_pascal
#print axioms BoundedWitness.rpairLe_min_no_repeat_upair
#print axioms BoundedWitness.rpairLe_min_height_bound
#print axioms BoundedWitness.rpairLe_min_witness_size_le_pascal
#print axioms BoundedWitness.coprime_mul_dvd
#print axioms BoundedWitness.cpStateList_length
#print axioms BoundedWitness.depthOrRight_leaves_ge_pascal
#print axioms BoundedWitness.coprimePascal_depth_congruence
#print axioms BoundedWitness.coprimePascal_min_leaves_and_size
#print axioms BoundedWitness.coprimePascal_pascalTree_achieves

end BoundedWitness
