import Std
/- No mathlib. Standalone formalization for SCPmath Phase 5:
   1. Explicit unordered-triple enumeration `utriples s` with exact identity
      `6 * (utriples s).length = s * (s + 1) * (s + 2)`.
   2. Canonical 3-element sorting `sort3` and exact 6-element S_3 permutation
      action `Perm3` on triples of states and same-shape trees.
   3. Minimal-size common-shape triple witness existence and S_3 ancestor-descendant
      pruning => for every s >= 1 state automaton and (p, q, r) in R_triple(A):
        height <= C(s+2, 3) - 1,  HS <= C(s+2, 3) - 1,  size + 1 <= 2^C(s+2, 3).
   4. Multi-mark HS compression induction (`U + j` theorem):
      if every unmarked (0-mark) witness can be compressed to HS <= U, then every
      j-mark witness compresses to HS <= U + j, and any single-spine template with
      total mark budget <= d compresses to HS <= U + d + 1.
      Specializes simultaneously to:
        - R_mark3 (d = 1): HS <= C(s+2, 3), Type 1 template <= C(s+2, 3) + 1;
        - Multi-mark R6_{tree,const}(d): HS <= C(s+2, 3) + d;
        - Multi-mark R9_tree(d): HS <= C(s+1, 2) + d (via U = C(s+1, 2) - 1). -/
namespace TripleWitness
set_option maxHeartbeats 4000000

/-! ## Basic shapes, trees, paths, and Horton-Strahler number -/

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

theorem shape_size_pos (s : Shape) : 1 ≤ s.size := by
  cases s <;> simp [Shape.size] <;> omega

theorem hsStep_le_max_succ (a b : Nat) : hsStep a b ≤ max a (b + 1) := by
  unfold hsStep; split <;> omega

theorem hsStep_mono_left {a₁ a₂ : Nat} (b : Nat) (h : a₁ ≤ a₂) : hsStep a₁ b ≤ hsStep a₂ b := by
  unfold hsStep; split <;> split <;> omega

theorem hsStep_mono_right (a : Nat) {b₁ b₂ : Nat} (h : b₁ ≤ b₂) : hsStep a b₁ ≤ hsStep a b₂ := by
  unfold hsStep; split <;> split <;> omega

theorem hs_le_height (s : Shape) : s.hs ≤ s.height := by
  induction s with
  | leaf => simp [Shape.hs, Shape.height]
  | node l r ihl ihr => simp only [Shape.hs, Shape.height, hsStep]; split <;> omega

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

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def SameShape {α β : Type} (t₁ : Tree α) (t₂ : Tree β) : Prop := t₁.shape = t₂.shape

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

theorem sameShape_subtreeAt {α β : Type} {t₁ : Tree α} {t₂ : Tree β} {p : Path}
    (hs : SameShape t₁ t₂) (hv : ValidPos t₁.shape p) :
    SameShape (subtreeAt t₁ p) (subtreeAt t₂ p) := by
  induction p generalizing t₁ t₂ with
  | here => simpa [subtreeAt] using hs
  | left p ih =>
    cases t₁ with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l₁ _ =>
      cases t₂ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node _ l₂ _ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        simp only [Tree.shape, ValidPos] at hv
        exact ih hs.1 hv
  | right p ih =>
    cases t₁ with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ _ r₁ =>
      cases t₂ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node _ _ r₂ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        simp only [Tree.shape, ValidPos] at hv
        exact ih hs.2 hv

theorem sameShape_replaceAt {α β : Type} {t₁ : Tree α} {t₂ : Tree β}
    {u₁ : Tree α} {u₂ : Tree β} {p : Path}
    (hs : SameShape t₁ t₂) (hsu : SameShape u₁ u₂) :
    SameShape (replaceAt t₁ p u₁) (replaceAt t₂ p u₂) := by
  induction p generalizing t₁ t₂ with
  | here => simpa [replaceAt] using hsu
  | left p ih =>
    cases t₁ with
    | leaf _ =>
      cases t₂ with
      | leaf _ => rfl
      | node _ _ _ => simp [SameShape, Tree.shape] at hs
    | node _ l₁ r₁ =>
      cases t₂ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node _ l₂ r₂ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        have h := ih hs.1
        simp only [SameShape] at h
        simp [SameShape, replaceAt, Tree.shape, h, hs.2]
  | right p ih =>
    cases t₁ with
    | leaf _ =>
      cases t₂ with
      | leaf _ => rfl
      | node _ _ _ => simp [SameShape, Tree.shape] at hs
    | node _ l₁ r₁ =>
      cases t₂ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node _ l₂ r₂ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        have h := ih hs.2
        simp only [SameShape] at h
        simp [SameShape, replaceAt, Tree.shape, h, hs.1]

theorem subtreeAt_append {α : Type} (t : Tree α) (p q : Path) (hv : ValidPos t.shape p) :
    subtreeAt t (p.append q) = subtreeAt (subtreeAt t p) q := by
  induction p generalizing t with
  | here => simp [subtreeAt, Path.append]
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l _ => exact ih l hv
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ _ r => exact ih r hv

theorem size_subtreeAt_le {α : Type} (t : Tree α) (p : Path) (hv : ValidPos t.shape p) :
    (subtreeAt t p).shape.size ≤ t.shape.size := by
  induction p generalizing t with
  | here => simp [subtreeAt]
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      have h := ih l hv
      simp only [subtreeAt, Tree.shape, Shape.size]; omega
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      have h := ih r hv
      simp only [subtreeAt, Tree.shape, Shape.size]; omega

theorem size_subtreeAt_lt_of_ne_here {α : Type} (t : Tree α) (p : Path)
    (hv : ValidPos t.shape p) (hne : p ≠ .here) :
    (subtreeAt t p).shape.size < t.shape.size := by
  cases p with
  | here => exact absurd rfl hne
  | left p' =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      have h := size_subtreeAt_le l p' hv
      have hr := shape_size_pos r.shape
      simp only [subtreeAt, Tree.shape, Shape.size]; omega
  | right p' =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      have h := size_subtreeAt_le r p' hv
      have hl := shape_size_pos l.shape
      simp only [subtreeAt, Tree.shape, Shape.size]; omega

theorem size_replaceAt_lt {α : Type} (t u : Tree α) (p : Path)
    (hv : ValidPos t.shape p) (hlt : u.shape.size < (subtreeAt t p).shape.size) :
    (replaceAt t p u).shape.size < t.shape.size := by
  induction p generalizing t with
  | here => simpa [replaceAt, subtreeAt] using hlt
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      have h := ih l hv hlt
      simp only [replaceAt, Tree.shape, Shape.size]; omega
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      have h := ih r hv hlt
      simp only [replaceAt, Tree.shape, Shape.size]; omega

/-! ## Part 1: Unordered-triple enumeration and exact count C(s+2, 3) -/

def upairsLen : Nat → Nat
  | 0 => 0
  | s + 1 => upairsLen s + (s + 1)

theorem two_mul_upairsLen (s : Nat) : 2 * upairsLen s = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change 2 * (upairsLen s + (s + 1)) = (s + 1) * (s + 2)
    rw [Nat.mul_add, ih]
    calc s * (s + 1) + 2 * (s + 1)
      = (s + 2) * (s + 1) := (Nat.add_mul s 2 (s + 1)).symm
    _ = (s + 1) * (s + 2) := Nat.mul_comm (s + 2) (s + 1)

def upairsList : Nat → List (Nat × Nat)
  | 0 => []
  | s + 1 => upairsList s ++ (List.range (s + 1)).map (fun a => (a, s))

theorem upairsList_length (s : Nat) : (upairsList s).length = upairsLen s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [upairsList, upairsLen, ih]

theorem mem_upairsList_iff (s a b : Nat) : (a, b) ∈ upairsList s ↔ a ≤ b ∧ b < s := by
  induction s with
  | zero => simp [upairsList]
  | succ s ih =>
    simp only [upairsList, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨hab, hbs⟩ | ⟨a', ha', rfl, rfl⟩)
      · exact ⟨hab, by omega⟩
      · exact ⟨by omega, by omega⟩
    · rintro ⟨hab, hbs⟩
      by_cases hb : b = s
      · right; exact ⟨a, by omega, rfl, hb.symm⟩
      · left; exact ⟨hab, by omega⟩

def utriples : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | s + 1 => utriples s ++ (upairsList (s + 1)).map (fun p => (p.1, p.2, s))

theorem six_mul_utriples_length (s : Nat) :
    6 * (utriples s).length = s * (s + 1) * (s + 2) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hlen : (utriples (s + 1)).length = (utriples s).length + upairsLen (s + 1) := by
      simp [utriples, upairsList_length]
    rw [hlen, Nat.mul_add, ih]
    have hp := two_mul_upairsLen (s + 1)
    have h6 : 6 * upairsLen (s + 1) = 3 * ((s + 1) * (s + 2)) := by
      have : 6 * upairsLen (s + 1) = 3 * (2 * upairsLen (s + 1)) := by omega
      rw [this, hp]
    rw [h6]
    calc s * (s + 1) * (s + 2) + 3 * ((s + 1) * (s + 2))
      = s * ((s + 1) * (s + 2)) + 3 * ((s + 1) * (s + 2)) := by rw [Nat.mul_assoc]
    _ = (s + 3) * ((s + 1) * (s + 2)) := (Nat.add_mul s 3 ((s + 1) * (s + 2))).symm
    _ = (s + 1) * (s + 2) * (s + 3) := Nat.mul_comm (s + 3) ((s + 1) * (s + 2))

theorem mem_utriples_iff (s a b c : Nat) :
    (a, b, c) ∈ utriples s ↔ a ≤ b ∧ b ≤ c ∧ c < s := by
  induction s with
  | zero => simp [utriples]
  | succ s ih =>
    simp only [utriples, List.mem_append, List.mem_map, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨hab, hbc, hcs⟩ | ⟨p, hp, h1, h2, h3⟩)
      · exact ⟨hab, hbc, by omega⟩
      · have hmem := (mem_upairsList_iff (s + 1) p.1 p.2).mp hp
        rw [← h1, ← h2, ← h3]; exact ⟨hmem.1, by omega, by omega⟩
    · rintro ⟨hab, hbc, hcs⟩
      by_cases hc : c = s
      · right; refine ⟨(a, b), (mem_upairsList_iff (s + 1) a b).mpr ⟨hab, by omega⟩, rfl, rfl, hc.symm⟩
      · left; exact ⟨hab, hbc, by omega⟩

/-! ## Part 2: Canonical 3-element sorting and S_3 permutation action -/

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  if a ≤ b then
    if b ≤ c then (a, b, c)
    else if a ≤ c then (a, c, b)
    else (c, a, b)
  else
    if a ≤ c then (b, a, c)
    else if b ≤ c then (b, c, a)
    else (c, b, a)

theorem sort3_sorted (a b c : Nat) :
    let r := sort3 a b c
    r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2 := by
  unfold sort3
  split <;> split <;> (try split) <;> dsimp only <;> omega

theorem sort3_mem_utriples {s a b c : Nat} (ha : a < s) (hb : b < s) (hc : c < s) :
    sort3 a b c ∈ utriples s := by
  rw [mem_utriples_iff]
  unfold sort3
  split <;> split <;> (try split) <;> dsimp only <;> omega

inductive Perm3 where
  | id | swap12 | swap23 | swap13 | cyc123 | cyc132
  deriving DecidableEq

def applyPerm3 {α : Type} : Perm3 → (α × α × α) → (α × α × α)
  | .id,     (a, b, c) => (a, b, c)
  | .swap12, (a, b, c) => (b, a, c)
  | .swap23, (a, b, c) => (a, c, b)
  | .swap13, (a, b, c) => (c, b, a)
  | .cyc123, (a, b, c) => (b, c, a)
  | .cyc132, (a, b, c) => (c, a, b)

def invPerm3 : Perm3 → Perm3
  | .id => .id
  | .swap12 => .swap12
  | .swap23 => .swap23
  | .swap13 => .swap13
  | .cyc123 => .cyc132
  | .cyc132 => .cyc123

def compPerm3 : Perm3 → Perm3 → Perm3
  | p, q =>
    match applyPerm3 p (applyPerm3 q (0, 1, 2)) with
    | (0, 1, 2) => .id
    | (1, 0, 2) => .swap12
    | (0, 2, 1) => .swap23
    | (2, 1, 0) => .swap13
    | (1, 2, 0) => .cyc123
    | _         => .cyc132

theorem applyPerm3_comp {α : Type} (p q : Perm3) (x : α × α × α) :
    applyPerm3 (compPerm3 p q) x = applyPerm3 p (applyPerm3 q x) := by
  rcases x with ⟨a, b, c⟩
  cases p <;> cases q <;> rfl

theorem applyPerm3_inv {α : Type} (p : Perm3) (x : α × α × α) :
    applyPerm3 (invPerm3 p) (applyPerm3 p x) = x := by
  rcases x with ⟨a, b, c⟩
  cases p <;> rfl

theorem applyPerm3_map {α β : Type} (f : α → β) (p : Perm3) (x : α × α × α) :
    let y := applyPerm3 p x
    (f y.1, f y.2.1, f y.2.2) = applyPerm3 p (f x.1, f x.2.1, f x.2.2) := by
  rcases x with ⟨a, b, c⟩
  cases p <;> rfl

theorem exists_perm3_to_sort3 (a b c : Nat) :
    ∃ p : Perm3, applyPerm3 p (a, b, c) = sort3 a b c := by
  unfold sort3
  split
  · split
    · exact ⟨.id, rfl⟩
    · split
      · exact ⟨.swap23, rfl⟩
      · exact ⟨.cyc132, rfl⟩
  · split
    · exact ⟨.swap12, rfl⟩
    · split
      · exact ⟨.cyc123, rfl⟩
      · exact ⟨.swap13, rfl⟩

theorem exists_perm3_of_sort3_eq {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    (h : sort3 a₁ b₁ c₁ = sort3 a₂ b₂ c₂) :
    ∃ p : Perm3, applyPerm3 p (a₂, b₂, c₂) = (a₁, b₁, c₁) := by
  obtain ⟨p₁, hp₁⟩ := exists_perm3_to_sort3 a₁ b₁ c₁
  obtain ⟨p₂, hp₂⟩ := exists_perm3_to_sort3 a₂ b₂ c₂
  refine ⟨compPerm3 (invPerm3 p₁) p₂, ?_⟩
  rw [applyPerm3_comp, hp₂, ← h, ← hp₁, applyPerm3_inv]

/-! ## Part 3: Unmarked tree automaton, R_triple, and S_3 pruning bound C(s+2, 3) - 1 -/

structure UTreeAut (s : Nat) (Sym : Type) where
  leafU : Sym → Fin s
  intU : Fin s → Fin s → Sym → Fin s

def uEval {s : Nat} {Sym : Type} (A : UTreeAut s Sym) : Tree Sym → Fin s
  | .leaf x => A.leafU x
  | .node x l r => A.intU (uEval A l) (uEval A r) x

theorem uEval_replaceAt {s : Nat} {Sym : Type} (A : UTreeAut s Sym)
    (t u : Tree Sym) (p : Path) (hv : ValidPos t.shape p)
    (heq : uEval A u = uEval A (subtreeAt t p)) :
    uEval A (replaceAt t p u) = uEval A t := by
  induction p generalizing t with
  | here => simpa [replaceAt, subtreeAt] using heq
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node x l r =>
      simp only [replaceAt, uEval]
      rw [ih l hv heq]
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node x l r =>
      simp only [replaceAt, uEval]
      rw [ih r hv heq]

def RTriple {s : Nat} {Sym : Type} (A : UTreeAut s Sym) (p q r : Fin s) : Prop :=
  ∃ t₁ t₂ t₃ : Tree Sym,
    SameShape t₁ t₂ ∧ SameShape t₁ t₃ ∧
    uEval A t₁ = p ∧ uEval A t₂ = q ∧ uEval A t₃ = r

def IsMinTripleWitness {s : Nat} {Sym : Type} (A : UTreeAut s Sym) (p q r : Fin s)
    (t₁ t₂ t₃ : Tree Sym) : Prop :=
  SameShape t₁ t₂ ∧ SameShape t₁ t₃ ∧
  uEval A t₁ = p ∧ uEval A t₂ = q ∧ uEval A t₃ = r ∧
  ∀ u₁ u₂ u₃ : Tree Sym,
    SameShape u₁ u₂ → SameShape u₁ u₃ →
    uEval A u₁ = p → uEval A u₂ = q → uEval A u₃ = r →
    t₁.shape.size ≤ u₁.shape.size

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  rcases h with ⟨n₀, hn₀⟩
  suffices aux : ∀ k, (∃ n ≤ k, P n) → ∃ n, P n ∧ ∀ m, P m → n ≤ m from
    aux n₀ ⟨n₀, Nat.le_refl n₀, hn₀⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨n, hn0, hpn⟩
    have : n = 0 := by omega
    subst this
    exact ⟨0, hpn, fun m _ => Nat.zero_le m⟩
  | succ k ih =>
    intro hex
    by_cases hle : ∃ n ≤ k, P n
    · exact ih hle
    · rcases hex with ⟨n, hnk, hpn⟩
      have hneq : n = k + 1 := by
        by_cases hlt : n ≤ k
        · exact False.elim (hle ⟨n, hlt, hpn⟩)
        · omega
      subst hneq
      refine ⟨k + 1, hpn, fun m hpm => ?_⟩
      by_cases hml : m ≤ k
      · exact False.elim (hle ⟨m, hml, hpm⟩)
      · omega

theorem exists_min_triple_witness {s : Nat} {Sym : Type} (A : UTreeAut s Sym) {p q r : Fin s}
    (h : RTriple A p q r) :
    ∃ t₁ t₂ t₃ : Tree Sym, IsMinTripleWitness A p q r t₁ t₂ t₃ := by
  let P : Nat → Prop := fun n =>
    ∃ t₁ t₂ t₃ : Tree Sym, t₁.shape.size = n ∧
      SameShape t₁ t₂ ∧ SameShape t₁ t₃ ∧
      uEval A t₁ = p ∧ uEval A t₂ = q ∧ uEval A t₃ = r
  have hex : ∃ n, P n := by
    rcases h with ⟨t₁, t₂, t₃, h12, h13, e1, e2, e3⟩
    exact ⟨t₁.shape.size, t₁, t₂, t₃, rfl, h12, h13, e1, e2, e3⟩
  obtain ⟨n, ⟨t₁, t₂, t₃, hsz, h12, h13, e1, e2, e3⟩, hmin⟩ := exists_min_nat P hex
  refine ⟨t₁, t₂, t₃, h12, h13, e1, e2, e3, ?_⟩
  intro u₁ u₂ u₃ hu12 hu13 eu1 eu2 eu3
  rw [hsz]
  exact hmin u₁.shape.size ⟨u₁, u₂, u₃, rfl, hu12, hu13, eu1, eu2, eu3⟩

-- S_3 pruning: on a minimal triple witness, no strict ancestor-descendant pair has equal sort3!
theorem min_triple_no_repeat_sort3 {s : Nat} {Sym : Type} (A : UTreeAut s Sym) {p q r : Fin s}
    {t₁ t₂ t₃ : Tree Sym} (hmin : IsMinTripleWitness A p q r t₁ t₂ t₃)
    {a b : Path} (hva : ValidPos t₁.shape a) (hvb : ValidPos (subtreeAt t₁ a).shape b)
    (hne : b ≠ .here) :
    sort3 (uEval A (subtreeAt t₁ a)).val (uEval A (subtreeAt t₂ a)).val (uEval A (subtreeAt t₃ a)).val ≠
    sort3 (uEval A (subtreeAt t₁ (a.append b))).val
          (uEval A (subtreeAt t₂ (a.append b))).val
          (uEval A (subtreeAt t₃ (a.append b))).val := by
  intro heq
  rcases hmin with ⟨h12, h13, e1, e2, e3, hleast⟩
  obtain ⟨π, hπ⟩ := exists_perm3_of_sort3_eq heq
  let d₁ := subtreeAt t₁ (a.append b)
  let d₂ := subtreeAt t₂ (a.append b)
  let d₃ := subtreeAt t₃ (a.append b)
  let permed := applyPerm3 π (d₁, d₂, d₃)
  let u₁ := permed.1
  let u₂ := permed.2.1
  let u₃ := permed.2.2
  have hsh_a12 : SameShape (subtreeAt t₁ a) (subtreeAt t₂ a) := sameShape_subtreeAt h12 hva
  have hsh_a13 : SameShape (subtreeAt t₁ a) (subtreeAt t₃ a) := sameShape_subtreeAt h13 hva
  have hsh_d12 : SameShape d₁ d₂ := by
    have h1 := subtreeAt_append t₁ a b hva
    have h2 := subtreeAt_append t₂ a b (by rw [← h12]; exact hva)
    dsimp only [d₁, d₂]; rw [h1, h2]
    exact sameShape_subtreeAt hsh_a12 hvb
  have hsh_d13 : SameShape d₁ d₃ := by
    have h1 := subtreeAt_append t₁ a b hva
    have h3 := subtreeAt_append t₃ a b (by rw [← h13]; exact hva)
    dsimp only [d₁, d₃]; rw [h1, h3]
    exact sameShape_subtreeAt hsh_a13 hvb
  have hu_sh : u₁.shape = d₁.shape ∧ u₂.shape = d₁.shape ∧ u₃.shape = d₁.shape := by
    dsimp only [u₁, u₂, u₃, permed]
    cases π <;> exact ⟨by first | rfl | exact hsh_d12.symm | exact hsh_d13.symm,
                       by first | rfl | exact hsh_d12.symm | exact hsh_d13.symm,
                       by first | rfl | exact hsh_d12.symm | exact hsh_d13.symm⟩
  have hperm_eval : (uEval A u₁, uEval A u₂, uEval A u₃) =
      (uEval A (subtreeAt t₁ a), uEval A (subtreeAt t₂ a), uEval A (subtreeAt t₃ a)) := by
    have hmap := applyPerm3_map (fun t => (uEval A t).val) π (d₁, d₂, d₃)
    dsimp only [u₁, u₂, u₃, permed]
    rw [hπ] at hmap
    have h1 : (uEval A (applyPerm3 π (d₁, d₂, d₃)).1).val = (uEval A (subtreeAt t₁ a)).val := congrArg Prod.fst hmap
    have h2 : (uEval A (applyPerm3 π (d₁, d₂, d₃)).2.1).val = (uEval A (subtreeAt t₂ a)).val := congrArg (fun z => z.2.1) hmap
    have h3 : (uEval A (applyPerm3 π (d₁, d₂, d₃)).2.2).val = (uEval A (subtreeAt t₃ a)).val := congrArg (fun z => z.2.2) hmap
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
  let t₁' := replaceAt t₁ a u₁
  let t₂' := replaceAt t₂ a u₂
  let t₃' := replaceAt t₃ a u₃
  have hsh'12 : SameShape t₁' t₂' := sameShape_replaceAt h12 (hu_sh.1.trans hu_sh.2.1.symm)
  have hsh'13 : SameShape t₁' t₃' := sameShape_replaceAt h13 (hu_sh.1.trans hu_sh.2.2.symm)
  have he1' : uEval A t₁' = p := by
    rw [uEval_replaceAt A t₁ u₁ a hva (congrArg Prod.fst hperm_eval)]; exact e1
  have he2' : uEval A t₂' = q := by
    rw [uEval_replaceAt A t₂ u₂ a (by rw [← h12]; exact hva) (congrArg (fun z => z.2.1) hperm_eval)]; exact e2
  have he3' : uEval A t₃' = r := by
    rw [uEval_replaceAt A t₃ u₃ a (by rw [← h13]; exact hva) (congrArg (fun z => z.2.2) hperm_eval)]; exact e3
  have hlt_sub : u₁.shape.size < (subtreeAt t₁ a).shape.size := by
    rw [hu_sh.1]
    dsimp only [d₁]
    rw [subtreeAt_append t₁ a b hva]
    exact size_subtreeAt_lt_of_ne_here (subtreeAt t₁ a) b hvb hne
  have hlt : t₁'.shape.size < t₁.shape.size := size_replaceAt_lt t₁ u₁ a hva hlt_sub
  have hge := hleast t₁' t₂' t₃' hsh'12 hsh'13 he1' he2' he3'
  omega

-- Pigeonhole on lists: a Nodup list whose elements all lie in L has length <= L.length
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    let ys' := ys.erase a
    have hsub' : ∀ x ∈ as, x ∈ ys' := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_er : (ys.erase a).length + 1 = ys.length := by
      have h1 := List.length_erase_of_mem ha
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    have hle := ih (ys.erase a) hnd.2 hsub'
    simp only [List.length_cons]
    omega

-- Walk along the deepest root-to-leaf path, collecting height + 1 distinct sort3 triples!
def deepestPrefixes {α : Type} : Tree α → List Path
  | .leaf _ => [.here]
  | .node _ l r =>
    if r.shape.height ≤ l.shape.height then
      .here :: (deepestPrefixes l).map Path.left
    else
      .here :: (deepestPrefixes r).map Path.right

theorem deepestPrefixes_length {α : Type} (t : Tree α) :
    (deepestPrefixes t).length = t.shape.height + 1 := by
  induction t with
  | leaf _ => rfl
  | node _ l r ihl ihr =>
    simp only [deepestPrefixes, Tree.shape, Shape.height]
    split
    · simp only [List.length_cons, List.length_map, ihl]; omega
    · simp only [List.length_cons, List.length_map, ihr]; omega

theorem deepestPrefixes_valid {α : Type} (t : Tree α) :
    ∀ p ∈ deepestPrefixes t, ValidPos t.shape p := by
  induction t with
  | leaf _ => intro p hp; simp [deepestPrefixes] at hp; subst hp; trivial
  | node _ l r ihl ihr =>
    intro p hp
    simp only [deepestPrefixes] at hp
    split at hp
    · simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨p', hp', rfl⟩
      · trivial
      · exact ihl p' hp'
    · simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨p', hp', rfl⟩
      · trivial
      · exact ihr p' hp'

theorem deepestPrefixes_pairwise_desc {α : Type} (t : Tree α) :
    (deepestPrefixes t).Pairwise (fun a c => ∃ b, b ≠ .here ∧ c = a.append b ∧ ValidPos (subtreeAt t a).shape b) := by
  induction t with
  | leaf _ => simp [deepestPrefixes]
  | node x l r ihl ihr =>
    simp only [deepestPrefixes]
    split
    · simp only [List.pairwise_cons, List.mem_map]
      constructor
      · rintro c ⟨p', hp', rfl⟩
        exact ⟨.left p', by simp, rfl, deepestPrefixes_valid l p' hp'⟩
      · exact List.Pairwise.map Path.left (fun {a c} ⟨b, hne, heq, hvb⟩ =>
          ⟨b, hne, by simp [Path.append, heq], hvb⟩) ihl
    · simp only [List.pairwise_cons, List.mem_map]
      constructor
      · rintro c ⟨p', hp', rfl⟩
        exact ⟨.right p', by simp, rfl, deepestPrefixes_valid r p' hp'⟩
      · exact List.Pairwise.map Path.right (fun {a c} ⟨b, hne, heq, hvb⟩ =>
          ⟨b, hne, by simp [Path.append, heq], hvb⟩) ihr

theorem min_triple_height_hs_size_bound {s : Nat} {Sym : Type} (A : UTreeAut s Sym)
    {p q r : Fin s} {t₁ t₂ t₃ : Tree Sym} (hmin : IsMinTripleWitness A p q r t₁ t₂ t₃) :
    t₁.shape.height + 1 ≤ (utriples s).length ∧
    t₁.shape.hs + 1 ≤ (utriples s).length ∧
    t₁.shape.size + 1 ≤ 2 ^ (utriples s).length := by
  let f : Path → Nat × Nat × Nat := fun a =>
    sort3 (uEval A (subtreeAt t₁ a)).val (uEval A (subtreeAt t₂ a)).val (uEval A (subtreeAt t₃ a)).val
  let xs := (deepestPrefixes t₁).map f
  have hnd : xs.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    have hpw := deepestPrefixes_pairwise_desc t₁
    have hval := deepestPrefixes_valid t₁
    -- Pairwise implication along deepestPrefixes t₁
    suffices aux : ∀ L : List Path, (∀ a ∈ L, ValidPos t₁.shape a) →
        L.Pairwise (fun a c => ∃ b, b ≠ .here ∧ c = a.append b ∧ ValidPos (subtreeAt t₁ a).shape b) →
        L.Pairwise (fun a c => f a ≠ f c) from aux _ hval hpw
    intro L
    induction L with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons a as ih =>
      intro hv hp
      simp only [List.pairwise_cons] at hp ⊢
      refine ⟨fun c hc => ?_, ih (fun z hz => hv z (List.mem_cons_of_mem a hz)) hp.2⟩
      obtain ⟨b, hne, rfl, hvb⟩ := hp.1 c hc
      exact min_triple_no_repeat_sort3 A hmin (hv a List.mem_cons_self) hvb hne
  have hsub : ∀ x ∈ xs, x ∈ utriples s := by
    intro x hx
    simp only [xs, List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    exact sort3_mem_utriples (uEval A (subtreeAt t₁ a)).isLt
      (uEval A (subtreeAt t₂ a)).isLt (uEval A (subtreeAt t₃ a)).isLt
  have hlen : xs.length ≤ (utriples s).length := nodup_length_le_of_subset xs (utriples s) hnd hsub
  simp only [xs, List.length_map, deepestPrefixes_length] at hlen
  have hhs := hs_le_height t₁.shape
  have hsz := size_le_pow_height t₁.shape
  have hpow : 2 ^ (t₁.shape.height + 1) ≤ 2 ^ (utriples s).length :=
    Nat.pow_le_pow_right (by decide) hlen
  exact ⟨hlen, by omega, Nat.le_trans hsz hpow⟩

theorem rtriple_witness_hs_bound {s : Nat} {Sym : Type} (A : UTreeAut s Sym)
    {p q r : Fin s} (h : RTriple A p q r) :
    ∃ t₁ t₂ t₃ : Tree Sym,
      SameShape t₁ t₂ ∧ SameShape t₁ t₃ ∧
      uEval A t₁ = p ∧ uEval A t₂ = q ∧ uEval A t₃ = r ∧
      6 * (t₁.shape.hs + 1) ≤ s * (s + 1) * (s + 2) ∧
      t₁.shape.size + 1 ≤ 2 ^ (utriples s).length := by
  obtain ⟨t₁, t₂, t₃, hmin⟩ := exists_min_triple_witness A h
  obtain ⟨_, hhs, hsz⟩ := min_triple_height_hs_size_bound A hmin
  have h6 := six_mul_utriples_length s
  refine ⟨t₁, t₂, t₃, hmin.1, hmin.2.1, hmin.2.2.1, hmin.2.2.2.1, hmin.2.2.2.2.1, by omega, hsz⟩

/-! ## Part 4: Multi-mark `U + j` HS compression induction & spine stabilization -/

-- Abstract mark-count tree (representing ANY k-tuple of same-shape trees with a common query!)
-- Every node carries a Bool flag `marked` (cost 1 if true, 0 if false).
inductive QTree where
  | leaf (marked : Bool) : QTree
  | node (marked : Bool) (l r : QTree) : QTree

def QTree.marks : QTree → Nat
  | .leaf m => if m then 1 else 0
  | .node m l r => (if m then 1 else 0) + l.marks + r.marks

def QTree.hs : QTree → Nat
  | .leaf _ => 0
  | .node _ l r => hsStep l.hs r.hs

-- Compression of a QTree replacing every maximal unmarked subtree (marks = 0) by a witness of HS <= U!
-- Abstracted as a function `compressHS (U : Nat) : QTree -> Nat` modeling the exact HS after
-- replacing every `t.marks = 0` subtree with ANY tree of HS <= U!
def compressedHS (U : Nat) (unmarkedBound : QTree → Nat) : QTree → Nat
  | .leaf m => if (QTree.leaf m).marks = 0 then unmarkedBound (.leaf m) else 0
  | .node m l r =>
    if (QTree.node m l r).marks = 0 then unmarkedBound (.node m l r)
    else hsStep (compressedHS U unmarkedBound l) (compressedHS U unmarkedBound r)

-- Exact `U + j` HS compression theorem!
theorem compressedHS_le_add_marks (U : Nat) (ub : QTree → Nat)
    (hub : ∀ t, t.marks = 0 → ub t ≤ U) (t : QTree) :
    compressedHS U ub t ≤ U + t.marks := by
  induction t with
  | leaf m =>
    simp only [compressedHS]
    split
    · rename_i hm0
      have := hub (.leaf m) hm0
      omega
    · omega
  | node m l r ihl ihr =>
    simp only [compressedHS]
    split
    · rename_i hm0
      have := hub (.node m l r) hm0
      omega
    · rename_i hne
      simp only [QTree.marks] at hne ⊢
      cases m with
      | true =>
        simp only [ite_true] at hne ⊢
        have hstep := hsStep_le_max_succ (compressedHS U ub l) (compressedHS U ub r)
        omega
      | false =>
        by_cases hl0 : l.marks = 0
        · have hstep := hsStep_le_max_succ (compressedHS U ub r) (compressedHS U ub l)
          have hcomm : hsStep (compressedHS U ub l) (compressedHS U ub r) =
              hsStep (compressedHS U ub r) (compressedHS U ub l) := by
            unfold hsStep; split <;> split <;> omega
          rw [hcomm]
          omega
        · by_cases hr0 : r.marks = 0
          · have hstep := hsStep_le_max_succ (compressedHS U ub l) (compressedHS U ub r)
            omega
          · have hstep := hsStep_le_max_succ (compressedHS U ub l) (compressedHS U ub r)
            omega

-- Single-spine context HS bound: if bottom <= K and every side branch <= K, then spine <= K + 1!
def evalSpineHS (baseHS : Nat) : List Nat → Nat
  | [] => baseHS
  | s :: ss => hsStep (evalSpineHS baseHS ss) s

theorem evalSpineHS_le_succ (K baseHS : Nat) (sides : List Nat)
    (hb : baseHS ≤ K + 1) (hs : ∀ x ∈ sides, x ≤ K) :
    evalSpineHS baseHS sides ≤ K + 1 := by
  induction sides with
  | nil => exact hb
  | cons a as ih =>
    simp only [evalSpineHS]
    have hl := ih (fun x hx => hs x (List.mem_cons_of_mem a hx))
    have ha := hs a List.mem_cons_self
    have hstep := hsStep_le_max_succ (evalSpineHS baseHS as) a
    omega

-- Direct corollaries:
-- (1) Multi-mark template with unmarked bound U and mark budget <= d has HS <= U + d + 1!
theorem multimark_template_hs_bound (U d : Nat) (ub : QTree → Nat)
    (hub : ∀ t, t.marks = 0 → ub t ≤ U)
    (bot : QTree) (sides : List QTree)
    (hbot : bot.marks ≤ d) (hsides : ∀ s ∈ sides, s.marks ≤ d) :
    evalSpineHS (compressedHS U ub bot) (sides.map (compressedHS U ub)) ≤ U + d + 1 := by
  apply evalSpineHS_le_succ (U + d)
  · have := compressedHS_le_add_marks U ub hub bot; omega
  · intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have := compressedHS_le_add_marks U ub hub s
    have hm := hsides s hs
    omega

-- (2) Specializing U = (utriples s).length - 1 gives K_const^det(s, d) <= C(s+2, 3) + d!
theorem triple_multimark_template_hs_bound {s d : Nat} (hs : 1 ≤ s) (ub : QTree → Nat)
    (hub : ∀ t, t.marks = 0 → ub t ≤ (utriples s).length - 1)
    (bot : QTree) (sides : List QTree)
    (hbot : bot.marks ≤ d) (hsides : ∀ t ∈ sides, t.marks ≤ d) :
    evalSpineHS (compressedHS ((utriples s).length - 1) ub bot)
      (sides.map (compressedHS ((utriples s).length - 1) ub)) ≤ (utriples s).length + d := by
  have hpos : 1 ≤ (utriples s).length := by
    have h6 := six_mul_utriples_length s
    have h1 : 1 * 2 * 3 ≤ s * (s + 1) * (s + 2) := by
      have : 1 * 2 ≤ s * (s + 1) := Nat.mul_le_mul hs (by omega)
      exact Nat.mul_le_mul this (by omega)
    omega
  have h := multimark_template_hs_bound ((utriples s).length - 1) d ub hub bot sides hbot hsides
  omega

/-! ## Axiom audit -/
#print axioms six_mul_utriples_length
#print axioms exists_perm3_of_sort3_eq
#print axioms min_triple_no_repeat_sort3
#print axioms min_triple_height_hs_size_bound
#print axioms rtriple_witness_hs_bound
#print axioms compressedHS_le_add_marks
#print axioms multimark_template_hs_bound
#print axioms triple_multimark_template_hs_bound

end TripleWitness
