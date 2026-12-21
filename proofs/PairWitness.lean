import Std
/- No mathlib. Standalone formalization for R9 Phase 3:
   - Unordered pair enumeration upairsFrom with 2 * len = s * (s + 1).
   - Subtree extraction/replacement and minimal-size common-shape pair witnesses.
   - Equal and swapped ancestor-descendant pair pruning => height, HS <= s(s+1)/2 - 1
     and size + 1 <= 2^(s(s+1)/2).
   - Sharp Q_reach bound: height, HS <= s - 1.
   - Single-mark R_mark witness bound: HS <= s(s+1)/2.
   - Spine template repetition bound: HS <= s(s+1)/2 (unmarked / spine mark)
     and HS <= s(s+1)/2 + 1 (side-branch mark). -/
namespace PairWitness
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

theorem hsStep_ge_left (a b : Nat) : a ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_ge_right (a b : Nat) : b ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_le_max_succ (a b : Nat) : hsStep a b ≤ max a (b + 1) := by
  unfold hsStep; split <;> omega

theorem hs_le_height (s : Shape) : s.hs ≤ s.height := by
  induction s with
  | leaf => simp [Shape.hs, Shape.height]
  | node l r ihl ihr =>
    simp only [Shape.hs, Shape.height, hsStep]
    split <;> omega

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

theorem shape_size_pos (s : Shape) : 1 ≤ s.size := by
  cases s <;> simp [Shape.size] <;> omega

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def SameShape {α β : Type} (t₁ : Tree α) (t₂ : Tree β) : Prop :=
  t₁.shape = t₂.shape

theorem sameShape_size {α β : Type} {t₁ : Tree α} {t₂ : Tree β}
    (hs : SameShape t₁ t₂) : t₁.shape.size = t₂.shape.size := by
  rw [hs]

inductive Path where
  | here : Path
  | left : Path → Path
  | right : Path → Path
  deriving DecidableEq

def Path.append : Path → Path → Path
  | .here, q => q
  | .left p, q => .left (p.append q)
  | .right p, q => .right (p.append q)

theorem Path.append_here (p : Path) : p.append .here = p := by
  induction p with
  | here => rfl
  | left p ih => simp [Path.append, ih]
  | right p ih => simp [Path.append, ih]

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
    | node _ l₁ r₁ =>
      cases t₂ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node _ l₂ r₂ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        simp only [Tree.shape, ValidPos] at hv
        exact ih hs.1 hv
  | right p ih =>
    cases t₁ with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l₁ r₁ =>
      cases t₂ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node _ l₂ r₂ =>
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
        have h : (replaceAt l₁ p u₁).shape = (replaceAt l₂ p u₂).shape := ih hs.1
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
        have h : (replaceAt r₁ p u₁).shape = (replaceAt r₂ p u₂).shape := ih hs.2
        simp [SameShape, replaceAt, Tree.shape, h, hs.1]

theorem subtreeAt_append {α : Type} (t : Tree α) (p q : Path)
    (hv : ValidPos t.shape p) :
    subtreeAt t (p.append q) = subtreeAt (subtreeAt t p) q := by
  induction p generalizing t with
  | here => simp [subtreeAt, Path.append]
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l _ =>
      simp only [Tree.shape, ValidPos] at hv
      exact ih l hv
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ _ r =>
      simp only [Tree.shape, ValidPos] at hv
      exact ih r hv

theorem validPos_append {α : Type} (t : Tree α) (p q : Path)
    (hp : ValidPos t.shape p) (hq : ValidPos (subtreeAt t p).shape q) :
    ValidPos t.shape (p.append q) := by
  induction p generalizing t with
  | here => simpa [subtreeAt, Path.append] using hq
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hp
    | node _ l _ =>
      simp only [Tree.shape, ValidPos] at hp ⊢
      exact ih l hp hq
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hp
    | node _ _ r =>
      simp only [Tree.shape, ValidPos] at hp ⊢
      exact ih r hp hq

theorem size_subtreeAt_le {α : Type} (t : Tree α) (p : Path) (hv : ValidPos t.shape p) :
    (subtreeAt t p).shape.size ≤ t.shape.size := by
  induction p generalizing t with
  | here => simp [subtreeAt]
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      simp only [Tree.shape, ValidPos] at hv
      have h := ih l hv
      simp only [subtreeAt, Tree.shape, Shape.size]
      omega
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      simp only [Tree.shape, ValidPos] at hv
      have h := ih r hv
      simp only [subtreeAt, Tree.shape, Shape.size]
      omega

theorem size_subtreeAt_lt_of_ne_here {α : Type} (t : Tree α) (p : Path)
    (hv : ValidPos t.shape p) (hne : p ≠ .here) :
    (subtreeAt t p).shape.size < t.shape.size := by
  cases p with
  | here => exact absurd rfl hne
  | left p' =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      simp only [Tree.shape, ValidPos] at hv
      have h := size_subtreeAt_le l p' hv
      simp only [subtreeAt, Tree.shape, Shape.size]
      have hr := shape_size_pos r.shape
      omega
  | right p' =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      simp only [Tree.shape, ValidPos] at hv
      have h := size_subtreeAt_le r p' hv
      simp only [subtreeAt, Tree.shape, Shape.size]
      have hl := shape_size_pos l.shape
      omega

theorem size_replaceAt_lt {α : Type} (t u : Tree α) (p : Path)
    (hv : ValidPos t.shape p)
    (hlt : u.shape.size < (subtreeAt t p).shape.size) :
    (replaceAt t p u).shape.size < t.shape.size := by
  induction p generalizing t with
  | here => simpa [replaceAt, subtreeAt] using hlt
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      simp only [Tree.shape, ValidPos] at hv
      simp only [subtreeAt] at hlt
      have h := ih l hv hlt
      simp only [replaceAt, Tree.shape, Shape.size]
      omega
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node _ l r =>
      simp only [Tree.shape, ValidPos] at hv
      simp only [subtreeAt] at hlt
      have h := ih r hv hlt
      simp only [replaceAt, Tree.shape, Shape.size]
      omega

theorem exists_longest_path (s : Shape) :
    ∃ p : Path, ValidPos s p ∧ ∀ q : Path, ValidPos s q → True := by
  exact ⟨.here, by cases s <;> trivial, fun _ _ => trivial⟩

def pathLen : Path → Nat
  | .here => 0
  | .left p => pathLen p + 1
  | .right p => pathLen p + 1

def longestPath : Shape → Path
  | .leaf => .here
  | .node l r =>
    if r.height ≤ l.height then .left (longestPath l) else .right (longestPath r)

theorem longestPath_valid (s : Shape) : ValidPos s (longestPath s) := by
  induction s with
  | leaf => trivial
  | node l r ihl ihr =>
    unfold longestPath
    split <;> simp [ValidPos, ihl, ihr]

theorem longestPath_len (s : Shape) : pathLen (longestPath s) = s.height := by
  induction s with
  | leaf => rfl
  | node l r ihl ihr =>
    unfold longestPath
    simp only [Shape.height]
    split <;> simp only [pathLen, ihl, ihr] <;> omega

def prefixes : Path → List Path
  | .here => [.here]
  | .left p => .here :: (prefixes p).map .left
  | .right p => .here :: (prefixes p).map .right

theorem prefixes_length (p : Path) : (prefixes p).length = pathLen p + 1 := by
  induction p with
  | here => rfl
  | left p ih => simp [prefixes, pathLen, ih]
  | right p ih => simp [prefixes, pathLen, ih]

theorem prefixes_valid {s : Shape} {p : Path} (hv : ValidPos s p) :
    ∀ x ∈ prefixes p, ValidPos s x := by
  induction p generalizing s with
  | here =>
    intro x hx
    simp [prefixes] at hx
    subst hx; trivial
  | left p ih =>
    cases s with
    | leaf => simp [ValidPos] at hv
    | node l r =>
      simp only [ValidPos] at hv
      intro x hx
      simp only [prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · trivial
      · exact ih hv y hy
  | right p ih =>
    cases s with
    | leaf => simp [ValidPos] at hv
    | node l r =>
      simp only [ValidPos] at hv
      intro x hx
      simp only [prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · trivial
      · exact ih hv y hy

def IsStrictPrefix : Path → Path → Prop
  | .here, .left _ => True
  | .here, .right _ => True
  | .left p, .left q => IsStrictPrefix p q
  | .right p, .right q => IsStrictPrefix p q
  | _, _ => False

theorem isStrictPrefix_exists_suffix {p q : Path} (h : IsStrictPrefix p q) :
    ∃ r : Path, r ≠ .here ∧ q = p.append r := by
  induction p generalizing q with
  | here =>
    cases q with
    | here => simp [IsStrictPrefix] at h
    | left q' => exact ⟨.left q', by simp, rfl⟩
    | right q' => exact ⟨.right q', by simp, rfl⟩
  | left p ih =>
    cases q with
    | left q' =>
      obtain ⟨r, hne, hr⟩ := ih h
      exact ⟨r, hne, by simp [Path.append, hr]⟩
    | _ => simp [IsStrictPrefix] at h
  | right p ih =>
    cases q with
    | right q' =>
      obtain ⟨r, hne, hr⟩ := ih h
      exact ⟨r, hne, by simp [Path.append, hr]⟩
    | _ => simp [IsStrictPrefix] at h

theorem prefixes_nodup_and_ordered (p : Path) :
    (prefixes p).Pairwise (fun a b => IsStrictPrefix a b) := by
  induction p with
  | here => simp [prefixes]
  | left p ih =>
    simp only [prefixes, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨y, _, rfl⟩ := hb
      trivial
    · exact List.pairwise_map.mpr (ih.imp (fun h => h))
  | right p ih =>
    simp only [prefixes, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨y, _, rfl⟩ := hb
      trivial
    · exact List.pairwise_map.mpr (ih.imp (fun h => h))

/-! ## Unordered pairs enumeration -/

def upairsFrom {α : Type} : List α → List (α × α)
  | [] => []
  | a :: t => (a, a) :: t.map (fun b => (a, b)) ++ upairsFrom t

theorem upairsFrom_length_mul2 {α : Type} (l : List α) :
    2 * (upairsFrom l).length = l.length * (l.length + 1) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [upairsFrom, List.length_cons, List.length_append, List.length_map]
    have hmul : (t.length + 1) * (t.length + 1 + 1) =
        t.length * (t.length + 1) + 2 * t.length + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
      omega
    omega

theorem upairsFrom_pos {α : Type} {l : List α} (hne : l ≠ []) :
    1 ≤ (upairsFrom l).length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => simp [upairsFrom]

theorem mem_upairsFrom {α : Type} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) :
    (a, b) ∈ upairsFrom l ∨ (b, a) ∈ upairsFrom l := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.mem_cons] at ha hb
    simp only [upairsFrom, List.mem_append, List.mem_cons, List.mem_map]
    rcases ha with rfl | hat <;> rcases hb with rfl | hbt
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨b, hbt, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨a, hat, rfl⟩))
    · rcases ih hat hbt with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xt ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x (by simp)
    have hsub' : ∀ y ∈ xt, y ∈ ys.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (by simp [hy]))
    have hlen := ih hnd.2 hsub'
    have hpos : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]
      have : 1 ≤ ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

def canonPair {Q : Type} [DecidableEq Q] (qs : List Q) (u : Q × Q) : Q × Q :=
  if u ∈ upairsFrom qs then u else (u.2, u.1)

theorem canonPair_mem {Q : Type} [DecidableEq Q] {qs : List Q} {u : Q × Q}
    (h1 : u.1 ∈ qs) (h2 : u.2 ∈ qs) :
    canonPair qs u ∈ upairsFrom qs := by
  unfold canonPair
  by_cases h : u ∈ upairsFrom qs
  · simp [h]
  · simp only [h, ite_false]
    rcases mem_upairsFrom h1 h2 with hm | hm
    · exact absurd hm h
    · exact hm

theorem canonPair_eq_imp {Q : Type} [DecidableEq Q] {qs : List Q} {u v : Q × Q}
    (heq : canonPair qs u = canonPair qs v) :
    u = v ∨ u = (v.2, v.1) := by
  unfold canonPair at heq
  cases u with | mk u1 u2 =>
  cases v with | mk v1 v2 =>
  by_cases hu : (u1, u2) ∈ upairsFrom qs <;> by_cases hv : (v1, v2) ∈ upairsFrom qs <;>
    simp [hu, hv] at heq
  · exact Or.inl (Prod.ext heq.1 heq.2)
  · exact Or.inr (Prod.ext heq.1 heq.2)
  · exact Or.inr (Prod.ext heq.2 heq.1)
  · exact Or.inl (Prod.ext heq.2 heq.1)

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  have aux : ∀ bound, (∃ n, n ≤ bound ∧ P n) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    intro bound
    induction bound with
    | zero =>
      rintro ⟨n, hle, hn⟩
      exact ⟨n, hn, fun k _ => by omega⟩
    | succ b ih =>
      rintro ⟨n, hle, hn⟩
      by_cases hprev : ∃ k, k ≤ b ∧ P k
      · exact ih hprev
      · refine ⟨n, hn, ?_⟩
        intro k hk
        by_cases hkb : k ≤ b
        · exact absurd ⟨k, hkb, hk⟩ hprev
        · omega
  obtain ⟨n, hn⟩ := h
  exact aux n ⟨n, Nat.le_refl n, hn⟩

/-! ## Automata, minimal pair witnesses, and upper bounds -/

structure TreeAut (Q Sym : Type) where
  leafU : Sym → Q
  leafM : Sym → Q
  intU : Q → Q → Sym → Q
  intM : Q → Q → Sym → Q
  out : Q → Bool

section Bounds
variable {Q Sym : Type} [DecidableEq Q]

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

omit [DecidableEq Q] in
theorem evalU_replaceAt (A : TreeAut Q Sym) (t u : Tree Sym) (p : Path)
    (hv : ValidPos t.shape p) (heq : evalU A (subtreeAt t p) = evalU A u) :
    evalU A (replaceAt t p u) = evalU A t := by
  induction p generalizing t with
  | here => simpa [replaceAt, subtreeAt] using heq.symm
  | left p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node x l r =>
      simp only [Tree.shape, ValidPos] at hv
      simp only [subtreeAt] at heq
      simp only [replaceAt, evalU, ih l hv heq]
  | right p ih =>
    cases t with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node x l r =>
      simp only [Tree.shape, ValidPos] at hv
      simp only [subtreeAt] at heq
      simp only [replaceAt, evalU, ih r hv heq]

def RPair (A : TreeAut Q Sym) (p q : Q) : Prop :=
  ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ evalU A t₁ = p ∧ evalU A t₂ = q

def QReach (A : TreeAut Q Sym) (q : Q) : Prop :=
  ∃ t : Tree Sym, evalU A t = q

def RMark (A : TreeAut Q Sym) (r₀ r₁ m₀ m₁ : Q) : Prop :=
  ∃ t₀ t₁ p, SameShape t₀ t₁ ∧ ValidPos t₀.shape p ∧
    evalU A t₀ = r₀ ∧ evalU A t₁ = r₁ ∧
    evalM A t₀ p = m₀ ∧ evalM A t₁ p = m₁

def IsMinPairWitness (A : TreeAut Q Sym) (p q : Q) (t₁ t₂ : Tree Sym) : Prop :=
  SameShape t₁ t₂ ∧ evalU A t₁ = p ∧ evalU A t₂ = q ∧
    ∀ s₁ s₂ : Tree Sym, SameShape s₁ s₂ → evalU A s₁ = p → evalU A s₂ = q →
      t₁.shape.size ≤ s₁.shape.size

omit [DecidableEq Q] in
theorem rpair_exists_min_witness (A : TreeAut Q Sym) {p q : Q} (hr : RPair A p q) :
    ∃ t₁ t₂ : Tree Sym, IsMinPairWitness A p q t₁ t₂ := by
  have hex : ∃ n, ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ evalU A t₁ = p ∧ evalU A t₂ = q ∧
      t₁.shape.size = n := by
    obtain ⟨t₁, t₂, hs, h1, h2⟩ := hr
    exact ⟨t₁.shape.size, t₁, t₂, hs, h1, h2, rfl⟩
  obtain ⟨m, ⟨t₁, t₂, hs, h1, h2, hsz⟩, hmin⟩ := exists_min_nat _ hex
  refine ⟨t₁, t₂, hs, h1, h2, ?_⟩
  intro s₁ s₂ hss hs1 hs2
  rw [hsz]
  exact hmin s₁.shape.size ⟨s₁, s₂, hss, hs1, hs2, rfl⟩

private theorem validPos_of_append {α : Type} (t : Tree α) (a r : Path)
    (hvb : ValidPos t.shape (a.append r)) : ValidPos t.shape a := by
  induction a generalizing t with
  | here => cases t <;> trivial
  | left a ih =>
    cases t with
    | leaf _ => simp [Path.append, Tree.shape, ValidPos] at hvb
    | node _ l _ =>
      simp only [Path.append, Tree.shape, ValidPos] at hvb ⊢
      exact ih l hvb
  | right a ih =>
    cases t with
    | leaf _ => simp [Path.append, Tree.shape, ValidPos] at hvb
    | node _ _ r' =>
      simp only [Path.append, Tree.shape, ValidPos] at hvb ⊢
      exact ih r' hvb

private theorem validPos_suffix_of_append {α : Type} (t : Tree α) (a r : Path)
    (hvb : ValidPos t.shape (a.append r)) : ValidPos (subtreeAt t a).shape r := by
  induction a generalizing t with
  | here => simpa [subtreeAt, Path.append] using hvb
  | left a ih =>
    cases t with
    | leaf _ => simp [Path.append, Tree.shape, ValidPos] at hvb
    | node _ l _ =>
      simp only [Path.append, Tree.shape, ValidPos] at hvb
      exact ih l hvb
  | right a ih =>
    cases t with
    | leaf _ => simp [Path.append, Tree.shape, ValidPos] at hvb
    | node _ _ r' =>
      simp only [Path.append, Tree.shape, ValidPos] at hvb
      exact ih r' hvb

omit [DecidableEq Q] in
theorem min_witness_no_repeat_upair (A : TreeAut Q Sym) {p q : Q} {t₁ t₂ : Tree Sym}
    (hmin : IsMinPairWitness A p q t₁ t₂)
    {a b : Path} (hpref : IsStrictPrefix a b) (hvb : ValidPos t₁.shape b) :
    let pa := (evalU A (subtreeAt t₁ a), evalU A (subtreeAt t₂ a))
    let pb := (evalU A (subtreeAt t₁ b), evalU A (subtreeAt t₂ b))
    pa ≠ pb ∧ pa ≠ (pb.2, pb.1) := by
  obtain ⟨hs, h1, h2, hsz⟩ := hmin
  obtain ⟨r, hrne, rfl⟩ := isStrictPrefix_exists_suffix hpref
  have hva : ValidPos t₁.shape a := validPos_of_append t₁ a r hvb
  have hvr : ValidPos (subtreeAt t₁ a).shape r := validPos_suffix_of_append t₁ a r hvb
  have hs_a : SameShape (subtreeAt t₁ a) (subtreeAt t₂ a) := sameShape_subtreeAt hs hva
  have hs_b : SameShape (subtreeAt t₁ (a.append r)) (subtreeAt t₂ (a.append r)) :=
    sameShape_subtreeAt hs hvb
  have hlt1 : (subtreeAt t₁ (a.append r)).shape.size < (subtreeAt t₁ a).shape.size := by
    rw [subtreeAt_append t₁ a r hva]
    exact size_subtreeAt_lt_of_ne_here (subtreeAt t₁ a) r hvr hrne
  have hlt2 : (subtreeAt t₂ (a.append r)).shape.size < (subtreeAt t₁ a).shape.size := by
    rw [← sameShape_size hs_b]
    exact hlt1
  have hva2 : ValidPos t₂.shape a := by rwa [← hs]
  constructor
  · intro heq
    have he1 : evalU A (subtreeAt t₁ a) = evalU A (subtreeAt t₁ (a.append r)) :=
      congrArg Prod.fst heq
    have he2 : evalU A (subtreeAt t₂ a) = evalU A (subtreeAt t₂ (a.append r)) :=
      congrArg Prod.snd heq
    let s₁ := replaceAt t₁ a (subtreeAt t₁ (a.append r))
    let s₂ := replaceAt t₂ a (subtreeAt t₂ (a.append r))
    have hss : SameShape s₁ s₂ := sameShape_replaceAt hs hs_b
    have hs1 : evalU A s₁ = p := (evalU_replaceAt A t₁ _ a hva he1).trans h1
    have hs2 : evalU A s₂ = q := (evalU_replaceAt A t₂ _ a hva2 he2).trans h2
    have hlt := size_replaceAt_lt t₁ _ a hva hlt1
    have hle := hsz s₁ s₂ hss hs1 hs2
    exact Nat.not_lt_of_ge hle hlt
  · intro hsw
    have he1 : evalU A (subtreeAt t₁ a) = evalU A (subtreeAt t₂ (a.append r)) :=
      congrArg Prod.fst hsw
    have he2 : evalU A (subtreeAt t₂ a) = evalU A (subtreeAt t₁ (a.append r)) :=
      congrArg Prod.snd hsw
    let s₁ := replaceAt t₁ a (subtreeAt t₂ (a.append r))
    let s₂ := replaceAt t₂ a (subtreeAt t₁ (a.append r))
    have hss : SameShape s₁ s₂ := sameShape_replaceAt hs hs_b.symm
    have hs1 : evalU A s₁ = p := (evalU_replaceAt A t₁ _ a hva he1).trans h1
    have hs2 : evalU A s₂ = q := (evalU_replaceAt A t₂ _ a hva2 he2).trans h2
    have hlt := size_replaceAt_lt t₁ _ a hva hlt2
    have hle := hsz s₁ s₂ hss hs1 hs2
    exact Nat.not_lt_of_ge hle hlt

theorem min_witness_height_bound (A : TreeAut Q Sym) (qs : List Q)
    (hqs : ∀ x : Q, x ∈ qs) {p q : Q} {t₁ t₂ : Tree Sym}
    (hmin : IsMinPairWitness A p q t₁ t₂) :
    t₁.shape.height + 1 ≤ (upairsFrom qs).length := by
  let lp := longestPath t₁.shape
  let ps := prefixes lp
  let f : Path → Q × Q := fun a =>
    canonPair qs (evalU A (subtreeAt t₁ a), evalU A (subtreeAt t₂ a))
  have hnd : (ps.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine (prefixes_nodup_and_ordered lp).imp_of_mem ?_
    intro a b _ hb hpref heq
    have hvb : ValidPos t₁.shape b := prefixes_valid (longestPath_valid t₁.shape) b hb
    have hne := min_witness_no_repeat_upair A hmin hpref hvb
    rcases canonPair_eq_imp heq with h1 | h2
    · exact hne.1 h1
    · exact hne.2 h2
  have hsub : ∀ x ∈ ps.map f, x ∈ upairsFrom qs := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact canonPair_mem (hqs _) (hqs _)
  have hlen := nodup_subset_length_le hnd hsub
  simp only [List.length_map, ps, prefixes_length, lp, longestPath_len] at hlen
  exact hlen

theorem rpair_low_witness (A : TreeAut Q Sym) (qs : List Q)
    (hqs : ∀ x : Q, x ∈ qs) {p q : Q} (hr : RPair A p q) :
    ∃ t₁ t₂ : Tree Sym, SameShape t₁ t₂ ∧ evalU A t₁ = p ∧ evalU A t₂ = q ∧
      t₁.shape.height ≤ qs.length * (qs.length + 1) / 2 - 1 ∧
      t₁.shape.hs ≤ qs.length * (qs.length + 1) / 2 - 1 ∧
      t₁.shape.size + 1 ≤ 2 ^ (qs.length * (qs.length + 1) / 2) := by
  obtain ⟨t₁, t₂, hmin⟩ := rpair_exists_min_witness A hr
  have hbd := min_witness_height_bound A qs hqs hmin
  have hmul := upairsFrom_length_mul2 qs
  have hpos : 1 ≤ qs.length := List.length_pos_of_mem (hqs p)
  have hU_eq : (upairsFrom qs).length = qs.length * (qs.length + 1) / 2 := by omega
  have hheight : t₁.shape.height ≤ qs.length * (qs.length + 1) / 2 - 1 := by omega
  have hhs : t₁.shape.hs ≤ qs.length * (qs.length + 1) / 2 - 1 :=
    Nat.le_trans (hs_le_height t₁.shape) hheight
  have hsz : t₁.shape.size + 1 ≤ 2 ^ (qs.length * (qs.length + 1) / 2) := by
    have h1 := size_le_pow_height t₁.shape
    have h2 : 2 ^ (t₁.shape.height + 1) ≤ 2 ^ (qs.length * (qs.length + 1) / 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨t₁, t₂, hmin.1, hmin.2.1, hmin.2.2.1, hheight, hhs, hsz⟩

theorem qreach_low_witness (A : TreeAut Q Sym) (qs : List Q)
    (hqs : ∀ x : Q, x ∈ qs) {q : Q} (hq : QReach A q) :
    ∃ t : Tree Sym, evalU A t = q ∧
      t.shape.height ≤ qs.length - 1 ∧
      t.shape.hs ≤ qs.length - 1 := by
  have hex : ∃ n, ∃ t : Tree Sym, evalU A t = q ∧ t.shape.size = n := by
    obtain ⟨t, ht⟩ := hq
    exact ⟨t.shape.size, t, ht, rfl⟩
  obtain ⟨m, ⟨t, ht, hsz⟩, hmin⟩ := exists_min_nat _ hex
  let lp := longestPath t.shape
  let ps := prefixes lp
  let f : Path → Q := fun a => evalU A (subtreeAt t a)
  have hnd : (ps.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine (prefixes_nodup_and_ordered lp).imp_of_mem ?_
    intro a b _ hb hpref heq
    have hvb : ValidPos t.shape b := prefixes_valid (longestPath_valid t.shape) b hb
    obtain ⟨r, hrne, rfl⟩ := isStrictPrefix_exists_suffix hpref
    have hva : ValidPos t.shape a := validPos_of_append t a r hvb
    have hvr : ValidPos (subtreeAt t a).shape r := validPos_suffix_of_append t a r hvb
    let s := replaceAt t a (subtreeAt t (a.append r))
    have hse : evalU A s = q := (evalU_replaceAt A t _ a hva heq).trans ht
    have hslt : s.shape.size < t.shape.size := by
      refine size_replaceAt_lt t _ a hva ?_
      rw [subtreeAt_append t a r hva]
      exact size_subtreeAt_lt_of_ne_here (subtreeAt t a) r hvr hrne
    have hle := hmin s.shape.size ⟨s, hse, rfl⟩
    omega
  have hlen := nodup_subset_length_le hnd (fun x _ => by
    simp only [List.mem_map] at *
    obtain ⟨a, _, rfl⟩ := ‹_›
    exact hqs _)
  simp only [List.length_map, ps, prefixes_length, lp, longestPath_len] at hlen
  have hheight : t.shape.height ≤ qs.length - 1 := by omega
  exact ⟨t, ht, hheight, Nat.le_trans (hs_le_height t.shape) hheight⟩

theorem rmark_low_hs (A : TreeAut Q Sym) (qs : List Q)
    (hqs : ∀ x : Q, x ∈ qs) {r₀ r₁ m₀ m₁ : Q}
    (hm : RMark A r₀ r₁ m₀ m₁) :
    ∃ t₀ t₁ p, SameShape t₀ t₁ ∧ ValidPos t₀.shape p ∧
      evalU A t₀ = r₀ ∧ evalU A t₁ = r₁ ∧
      evalM A t₀ p = m₀ ∧ evalM A t₁ p = m₁ ∧
      t₀.shape.hs ≤ qs.length * (qs.length + 1) / 2 := by
  obtain ⟨t₀, t₁, p, hs, hv, hu₀, hu₁, hm₀, hm₁⟩ := hm
  let B := qs.length * (qs.length + 1) / 2 - 1
  have hB_succ : B + 1 = qs.length * (qs.length + 1) / 2 := by
    have hpos : 1 ≤ qs.length := List.length_pos_of_mem (hqs r₀)
    have hmul := upairsFrom_length_mul2 qs
    have hup := upairsFrom_pos (show qs ≠ [] from fun he => by rw [he] at hpos; simp at hpos)
    omega
  suffices h : ∃ s₀ s₁, SameShape s₀ s₁ ∧ ValidPos s₀.shape p ∧
      evalU A s₀ = r₀ ∧ evalU A s₁ = r₁ ∧
      evalM A s₀ p = m₀ ∧ evalM A s₁ p = m₁ ∧
      s₀.shape.hs ≤ B + 1 by
    obtain ⟨s₀, s₁, hss, hvp, hu0, hu1, hm0, hm1, hhs⟩ := h
    exact ⟨s₀, s₁, p, hss, hvp, hu0, hu1, hm0, hm1, by omega⟩
  induction p generalizing t₀ t₁ r₀ r₁ m₀ m₁ with
  | here =>
    cases t₀ with
    | leaf x₀ =>
      cases t₁ with
      | leaf x₁ =>
        exact ⟨.leaf x₀, .leaf x₁, rfl, trivial, hu₀, hu₁, hm₀, hm₁, by simp [Tree.shape, Shape.hs]⟩
      | node _ _ _ => simp [SameShape, Tree.shape] at hs
    | node x₀ l₀ w₀ =>
      cases t₁ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node x₁ l₁ w₁ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        obtain ⟨l₀', l₁', hsl, hl₀, hl₁, _, hshl, _⟩ :=
          rpair_low_witness A qs hqs ⟨l₀, l₁, hs.1, rfl, rfl⟩
        obtain ⟨w₀', w₁', hsw, hw₀, hw₁, _, hshw, _⟩ :=
          rpair_low_witness A qs hqs ⟨w₀, w₁, hs.2, rfl, rfl⟩
        unfold SameShape at hsl hsw
        refine ⟨.node x₀ l₀' w₀', .node x₁ l₁' w₁',
          by simp [SameShape, Tree.shape, hsl, hsw], trivial,
          by simp [evalU, hl₀, hw₀] at hu₀ ⊢; exact hu₀,
          by simp [evalU, hl₁, hw₁] at hu₁ ⊢; exact hu₁,
          by simp [evalM, hl₀, hw₀] at hm₀ ⊢; exact hm₀,
          by simp [evalM, hl₁, hw₁] at hm₁ ⊢; exact hm₁,
          ?_⟩
        simp only [Tree.shape, Shape.hs]
        have := hsStep_le_max_succ l₀'.shape.hs w₀'.shape.hs
        omega
  | left p' ih =>
    cases t₀ with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node x₀ l₀ w₀ =>
      cases t₁ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node x₁ l₁ w₁ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        simp only [Tree.shape, ValidPos] at hv
        obtain ⟨l₀', l₁', hsl, hvl, hl₀, hl₁, hml₀, hml₁, hshl⟩ :=
          ih (t₀ := l₀) (t₁ := l₁) hs.1 hv rfl rfl rfl rfl
        obtain ⟨w₀', w₁', hsw, hw₀, hw₁, _, hshw, _⟩ :=
          rpair_low_witness A qs hqs ⟨w₀, w₁, hs.2, rfl, rfl⟩
        unfold SameShape at hsl hsw
        refine ⟨.node x₀ l₀' w₀', .node x₁ l₁' w₁',
          by simp [SameShape, Tree.shape, hsl, hsw],
          by simp [Tree.shape, ValidPos, hvl],
          by simp [evalU, hl₀, hw₀] at hu₀ ⊢; exact hu₀,
          by simp [evalU, hl₁, hw₁] at hu₁ ⊢; exact hu₁,
          by simp [evalM, hml₀, hw₀] at hm₀ ⊢; exact hm₀,
          by simp [evalM, hml₁, hw₁] at hm₁ ⊢; exact hm₁,
          ?_⟩
        simp only [Tree.shape, Shape.hs]
        have := hsStep_le_max_succ l₀'.shape.hs w₀'.shape.hs
        omega
  | right p' ih =>
    cases t₀ with
    | leaf _ => simp [Tree.shape, ValidPos] at hv
    | node x₀ l₀ w₀ =>
      cases t₁ with
      | leaf _ => simp [SameShape, Tree.shape] at hs
      | node x₁ l₁ w₁ =>
        simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
        simp only [Tree.shape, ValidPos] at hv
        obtain ⟨l₀', l₁', hsl, hl₀, hl₁, _, hshl, _⟩ :=
          rpair_low_witness A qs hqs ⟨l₀, l₁, hs.1, rfl, rfl⟩
        obtain ⟨w₀', w₁', hsw, hvw, hw₀, hw₁, hmw₀, hmw₁, hshw⟩ :=
          ih (t₀ := w₀) (t₁ := w₁) hs.2 hv rfl rfl rfl rfl
        unfold SameShape at hsl hsw
        refine ⟨.node x₀ l₀' w₀', .node x₁ l₁' w₁',
          by simp [SameShape, Tree.shape, hsl, hsw],
          by simp [Tree.shape, ValidPos, hvw],
          by simp [evalU, hl₀, hw₀] at hu₀ ⊢; exact hu₀,
          by simp [evalU, hl₁, hw₁] at hu₁ ⊢; exact hu₁,
          by simp [evalM, hl₀, hmw₀] at hm₀ ⊢; exact hm₀,
          by simp [evalM, hl₁, hmw₁] at hm₁ ⊢; exact hm₁,
          ?_⟩
        simp only [Tree.shape, Shape.hs]
        have := hsStep_le_max_succ w₀'.shape.hs l₀'.shape.hs
        have hcomm : hsStep l₀'.shape.hs w₀'.shape.hs = hsStep w₀'.shape.hs l₀'.shape.hs := by
          unfold hsStep; split <;> split <;> omega
        omega

/-! ## Template HS upper bound (unmarked, spine-marked, side-branch-marked) -/

inductive ShapeCtx where
  | hole : ShapeCtx
  | stepL (r : Shape) (outer : ShapeCtx) : ShapeCtx
  | stepR (l : Shape) (outer : ShapeCtx) : ShapeCtx

def evalCtxHS : ShapeCtx → Nat → Nat
  | .hole, h => h
  | .stepL r outer, h => evalCtxHS outer (hsStep h r.hs)
  | .stepR l outer, h => evalCtxHS outer (hsStep l.hs h)

def maxSideHS : ShapeCtx → Nat
  | .hole => 0
  | .stepL r outer => max r.hs (maxSideHS outer)
  | .stepR l outer => max l.hs (maxSideHS outer)

def repeatCtxHS (c : ShapeCtx) : Nat → Nat → Nat
  | 0, h => h
  | m + 1, h => evalCtxHS c (repeatCtxHS c m h)

omit [DecidableEq Q] in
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
      have hcomm : hsStep l.hs h = hsStep h l.hs := by unfold hsStep; split <;> split <;> omega
      rw [hcomm]
      exact hsStep_le_max_succ h l.hs
    omega

theorem repeatCtxHS_le (c : ShapeCtx) (m h : Nat) :
    repeatCtxHS c m h ≤ max h (maxSideHS c + 1) := by
  induction m with
  | zero => simp [repeatCtxHS]; omega
  | succ m ih =>
    simp only [repeatCtxHS]
    have h1 := evalCtxHS_le_succ_maxSide c (repeatCtxHS c m h)
    omega

theorem template_hs_upper_bound (s : Nat) (hs : 1 ≤ s)
    (c_loop_spine c_loop_side c_sep : ShapeCtx) (m h_base h_mark : Nat)
    (hside_spine : maxSideHS c_loop_spine ≤ s * (s + 1) / 2 - 1)
    (hside_side : maxSideHS c_loop_side ≤ s * (s + 1) / 2)
    (hside_sep : maxSideHS c_sep ≤ s - 1)
    (hbase : h_base ≤ s - 1)
    (hmark : h_mark ≤ s * (s + 1) / 2) :
    let B := s * (s + 1) / 2
    evalCtxHS c_sep (repeatCtxHS c_loop_spine m h_base) ≤ B ∧
    evalCtxHS c_sep (repeatCtxHS c_loop_side m h_base) ≤ B + 1 ∧
    repeatCtxHS c_loop_spine m (hsStep (repeatCtxHS c_loop_spine m h_base) h_mark) ≤ B + 1 := by
  have hBgeS : s ≤ s * (s + 1) / 2 := by
    have hmul : 2 * s ≤ s * (s + 1) := by
      have : s * (s + 1) = s * s + s := by rw [Nat.mul_add, Nat.mul_one]
      have hss : s ≤ s * s := Nat.le_trans (Nat.le_of_eq (Nat.mul_one s).symm) (Nat.mul_le_mul_left s hs)
      omega
    omega
  have hBpos : 1 ≤ s * (s + 1) / 2 := Nat.le_trans hs hBgeS
  have h1 : repeatCtxHS c_loop_spine m h_base ≤ s * (s + 1) / 2 := by
    have := repeatCtxHS_le c_loop_spine m h_base
    omega
  have h1s : evalCtxHS c_sep (repeatCtxHS c_loop_spine m h_base) ≤ s * (s + 1) / 2 := by
    have := evalCtxHS_le_succ_maxSide c_sep (repeatCtxHS c_loop_spine m h_base)
    omega
  have h2 : repeatCtxHS c_loop_side m h_base ≤ s * (s + 1) / 2 + 1 := by
    have := repeatCtxHS_le c_loop_side m h_base
    omega
  have h2s : evalCtxHS c_sep (repeatCtxHS c_loop_side m h_base) ≤ s * (s + 1) / 2 + 1 := by
    have := evalCtxHS_le_succ_maxSide c_sep (repeatCtxHS c_loop_side m h_base)
    omega
  have hstep : hsStep (repeatCtxHS c_loop_spine m h_base) h_mark ≤ s * (s + 1) / 2 + 1 :=
    Nat.le_trans (hsStep_le_max_succ (repeatCtxHS c_loop_spine m h_base) h_mark) (by omega)
  have h3 : repeatCtxHS c_loop_spine m (hsStep (repeatCtxHS c_loop_spine m h_base) h_mark) ≤
      s * (s + 1) / 2 + 1 := by
    have := repeatCtxHS_le c_loop_spine m (hsStep (repeatCtxHS c_loop_spine m h_base) h_mark)
    omega
  exact ⟨h1s, h2s, h3⟩

end Bounds

#print axioms upairsFrom_length_mul2
#print axioms min_witness_no_repeat_upair
#print axioms min_witness_height_bound
#print axioms rpair_low_witness
#print axioms qreach_low_witness
#print axioms rmark_low_hs
#print axioms repeatCtxHS_le
#print axioms template_hs_upper_bound
end PairWitness
