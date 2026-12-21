import Std
/- No mathlib. Standalone formalization for R9 Phase 3:
   Coprime-period synchronization automaton A_{m,n} (coprime m, n >= 2, s = m + n + 4):
   - L1: Every state has an unmarked witness of size <= 5.
   - L2: Any common-shape witness for (A_i, B_j) has all leaves at depth h >= 1 with
         (h - 1) mod m = i and (h - 1) mod n = j; target (A_{m-1}, B_{n-1}) forces mn | h, h >= mn.
   - L3: Minimal HS >= mn, minimal size + 1 >= 2^(mn+1), attained by perfect binary tree.
   - L4: For every fixed skeleton s with HS(s) <= mn, at most one right-sibling along the
         left spine can realize both A_{m-1} and B_{n-1}; answer tables fall into <= 4 classes.
   - L5: For HS <= mn + 1, repeating the A_{m-1}/B_{n-1} pair along the left spine from W
         (size 3) yields an exact INDEX encoding of size 3 + |b| * 2^(mn+1) with injective
         answer tables. -/
namespace CoprimePeriod
set_option maxHeartbeats 2000000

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

def pathLen : Path → Nat
  | .here => 0
  | .left p => pathLen p + 1
  | .right p => pathLen p + 1

def ValidPos : Shape → Path → Prop
  | _, .here => True
  | .leaf, .left _ => False
  | .leaf, .right _ => False
  | .node l _, .left p => ValidPos l p
  | .node _ r, .right p => ValidPos r p

def IsLeafAt : Shape → Path → Prop
  | .leaf, .here => True
  | .node l _, .left p => IsLeafAt l p
  | .node _ r, .right p => IsLeafAt r p
  | _, _ => False

def spinePath : Nat → Path
  | 0 => .here
  | k + 1 => .left (spinePath k)

def leftDepth : Shape → Nat
  | .leaf => 0
  | .node l _ => leftDepth l + 1

def rightSiblingAt : Shape → Nat → Option Shape
  | .leaf, _ => none
  | .node _ r, 0 => some r
  | .node l _, k + 1 => rightSiblingAt l k

def leftChildAt : Shape → Nat → Option Shape
  | .leaf, _ => none
  | .node l _, 0 => some l
  | .node l _, k + 1 => leftChildAt l k

def rightTreeAt {α : Type} : Tree α → Nat → Option (Tree α)
  | .leaf _, _ => none
  | .node _ _ r, 0 => some r
  | .node _ l _, k + 1 => rightTreeAt l k

def leftTreeAt {α : Type} : Tree α → Nat → Option (Tree α)
  | .leaf _, _ => none
  | .node _ l _, 0 => some l
  | .node _ l _, k + 1 => leftTreeAt l k

def perfectShape : Nat → Shape
  | 0 => .leaf
  | k + 1 => .node (perfectShape k) (perfectShape k)

theorem perfectShape_hs (k : Nat) : (perfectShape k).hs = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [perfectShape, Shape.hs, ih, hsStep]

theorem perfectShape_size (k : Nat) : (perfectShape k).size + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [perfectShape, Shape.size]
    have hstep : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    omega

theorem hsStep_ge_of_le_both {a b d : Nat} (ha : d ≤ a) (hb : d ≤ b) :
    d + 1 ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_ge_left (a b : Nat) : a ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_ge_right (a b : Nat) : b ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_le_iff (a b k : Nat) :
    hsStep a b ≤ k ↔ 1 ≤ k ∧ a ≤ k ∧ b ≤ k ∧ (a < k ∨ b < k) := by
  unfold hsStep; split <;> omega

/-! ## Automaton definition -/

inductive CState (m n : Nat) where
  | L : CState m n
  | W : CState m n
  | Y : CState m n
  | D : CState m n
  | A (i : Fin m) : CState m n
  | B (j : Fin n) : CState m n
  deriving DecidableEq

inductive CSym (m n : Nat) where
  | cA (i : Fin m) : CSym m n
  | cB (j : Fin n) : CSym m n
  | cW : CSym m n
  | cY : CSym m n
  | cD : CSym m n
  deriving DecidableEq

def outState {m n : Nat} : CState m n → Bool
  | .Y => true
  | _ => false

def isTargetA {m : Nat} (i : Fin m) : Bool := decide (i.val + 1 = m)
def isTargetB {n : Nat} (j : Fin n) : Bool := decide (j.val + 1 = n)

def stepU (m n : Nat) (ql qr : CState m n) (x : CSym m n) : CState m n :=
  match ql, qr with
  | .L, .L =>
    match x with
    | .cA i => if i.val = 0 then .A i else .D
    | .cB j => if j.val = 0 then .B j else .D
    | .cW => .W
    | .cY => .Y
    | .cD => .D
  | .L, .A i =>
    if i.val = 0 then
      match x with
      | .cA i' => .A i'
      | _ => .D
    else .D
  | .A i, .L =>
    if i.val = 0 then
      match x with
      | .cB j' => .B j'
      | _ => .D
    else .D
  | .A i₁, .A i₂ =>
    if i₁.val = i₂.val then
      .A ⟨(i₁.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt)⟩
    else .D
  | .B j₁, .B j₂ =>
    if j₁.val = j₂.val then
      .B ⟨(j₁.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt)⟩
    else .D
  | .W, .A r => if isTargetA r then .W else .D
  | .W, .B r => if isTargetB r then .W else .D
  | .Y, .A r => if isTargetA r then .Y else .D
  | .Y, .B r => if isTargetB r then .Y else .D
  | _, _ => .D

def stepM (m n : Nat) (ql qr : CState m n) : CState m n :=
  match ql, qr with
  | .W, .B r => if isTargetB r then .Y else .D
  | _, _ => .D

def evalU (m n : Nat) : Tree (CSym m n) → CState m n
  | .leaf _ => .L
  | .node x l r => stepU m n (evalU m n l) (evalU m n r) x

def evalM (m n : Nat) : Tree (CSym m n) → Path → CState m n
  | .leaf _, _ => .D
  | .node _ l r, .here => stepM m n (evalU m n l) (evalU m n r)
  | .node x l r, .left p => stepU m n (evalM m n l p) (evalU m n r) x
  | .node x l r, .right p => stepU m n (evalU m n l) (evalM m n r p) x

def Coprime (m n : Nat) : Prop := Nat.gcd m n = 1

private theorem bezout_aux (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  if ha : a = 0 then
    exact ⟨0, 1, by simp [ha]⟩
  else
    have _ : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
    obtain ⟨x, y, hxy⟩ := bezout_aux (b % a) a
    have hdiv : b % a + a * (b / a) = b := by
      have := Nat.div_add_mod b a
      omega
    have hdiv_int : ((b % a : Nat) : Int) + (a : Int) * ((b / a : Nat) : Int) = (b : Int) := by
      exact_mod_cast hdiv
    have hmod : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by
      rw [← hdiv_int, Int.add_sub_cancel]
    refine ⟨y - x * ((b / a : Nat) : Int), x, ?_⟩
    rw [Nat.gcd_rec a b, hxy, hmod]
    calc x * ((b : Int) - (a : Int) * ((b / a : Nat) : Int)) + y * (a : Int)
      = (x * (b : Int) - x * ((a : Int) * ((b / a : Nat) : Int))) + y * (a : Int) := by
          rw [Int.mul_sub]
    _ = (y * (a : Int) - x * (((b / a : Nat) : Int) * (a : Int))) + x * (b : Int) := by
          rw [Int.mul_comm (a : Int) ((b / a : Nat) : Int)]; omega
    _ = (y - x * ((b / a : Nat) : Int)) * (a : Int) + x * (b : Int) := by
          rw [Int.sub_mul, Int.mul_assoc]
termination_by a

theorem coprime_mul_dvd {m n h : Nat} (hc : Coprime m n) (hm : m ∣ h) (hn : n ∣ h) :
    m * n ∣ h := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨j, hj⟩ := hn
  obtain ⟨a, b, hbez⟩ := bezout_aux m n
  rw [hc, Int.ofNat_one] at hbez
  have hmk : (m : Int) * (k : Int) = (n : Int) * (j : Int) := by
    exact_mod_cast hj
  have hk_eq : (k : Int) = (n : Int) * (a * (j : Int) + b * (k : Int)) := by
    calc (k : Int)
      = 1 * (k : Int) := by rw [Int.one_mul]
    _ = (a * (m : Int) + b * (n : Int)) * (k : Int) := by rw [← hbez]
    _ = a * ((m : Int) * (k : Int)) + (n : Int) * (b * (k : Int)) := by
          rw [Int.add_mul, Int.mul_assoc a, Int.mul_assoc b, Int.mul_comm (n : Int) (k : Int),
              ← Int.mul_assoc b, Int.mul_comm (b * (k : Int)) (n : Int)]
    _ = a * ((n : Int) * (j : Int)) + (n : Int) * (b * (k : Int)) := by
          rw [hmk]
    _ = (n : Int) * (a * (j : Int)) + (n : Int) * (b * (k : Int)) := by
          rw [← Int.mul_assoc a, Int.mul_comm a (n : Int), Int.mul_assoc (n : Int)]
    _ = (n : Int) * (a * (j : Int) + b * (k : Int)) := by
          rw [← Int.mul_add]
  have hdvd_nat : n ∣ k := Int.ofNat_dvd.mp ⟨_, hk_eq⟩
  obtain ⟨q, rfl⟩ := hdvd_nat
  exact ⟨q, by rw [Nat.mul_assoc]⟩

/-! ## L1: All states reachable in <= 5 nodes -/

theorem all_states_reachable_le_5 (m n : Nat) (hm : 2 ≤ m) (q : CState m n) :
    ∃ t : Tree (CSym m n), t.shape.size ≤ 5 ∧ evalU m n t = q := by
  have hm0 : 0 < m := by omega
  cases q with
  | L => exact ⟨.leaf .cD, by simp [Tree.shape, Shape.size], rfl⟩
  | W => exact ⟨.node .cW (.leaf .cD) (.leaf .cD), by simp [Tree.shape, Shape.size], rfl⟩
  | Y => exact ⟨.node .cY (.leaf .cD) (.leaf .cD), by simp [Tree.shape, Shape.size], rfl⟩
  | D => exact ⟨.node .cD (.leaf .cD) (.leaf .cD), by simp [Tree.shape, Shape.size], rfl⟩
  | A i =>
    refine ⟨.node (.cA i) (.leaf .cD) (.node (.cA ⟨0, hm0⟩) (.leaf .cD) (.leaf .cD)),
      by simp [Tree.shape, Shape.size], ?_⟩
    simp [evalU, stepU]
  | B j =>
    refine ⟨.node (.cB j) (.node (.cA ⟨0, hm0⟩) (.leaf .cD) (.leaf .cD)) (.leaf .cD),
      by simp [Tree.shape, Shape.size], ?_⟩
    simp [evalU, stepU]

/-! ## L2: Common-shape leaf-depth congruences -/

theorem evalU_eq_L_iff_leaf (m n : Nat) (t : Tree (CSym m n)) :
    evalU m n t = .L ↔ t.shape = .leaf := by
  cases t with
  | leaf _ => simp [evalU, Tree.shape]
  | node x l r =>
    simp only [evalU, Tree.shape, reduceCtorEq, iff_false]
    unfold stepU
    cases evalU m n l <;> cases evalU m n r <;> dsimp only <;>
      first
      | exact CState.noConfusion
      | (cases x <;> dsimp only <;> first | exact CState.noConfusion | (split <;> exact CState.noConfusion))
      | (split <;> first | exact CState.noConfusion | (cases x <;> exact CState.noConfusion))

theorem stepU_eq_A_cases {m n : Nat} (hm : 2 ≤ m) {ql qr : CState m n} {x : CSym m n} {i : Fin m}
    (h : stepU m n ql qr x = .A i) :
    (ql = .L ∧ qr = .L ∧ i.val = 0) ∨
    (ql = .L ∧ qr = .A ⟨0, by omega⟩) ∨
    (∃ i' : Fin m, ql = .A i' ∧ qr = .A i' ∧ (i'.val + 1) % m = i.val) := by
  unfold stepU at h
  cases ql <;> cases qr <;> dsimp only at h
  · cases x <;> dsimp only at h
    · rename_i i0
      by_cases h0 : i0.val = 0
      · simp only [h0, ite_true, CState.A.injEq] at h
        exact Or.inl ⟨rfl, rfl, by rw [← h]; exact h0⟩
      · simp [h0] at h
    · split at h <;> simp at h
    · simp at h
    · simp at h
    · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rename_i i0
    by_cases h0 : i0.val = 0
    · simp only [h0, ite_true] at h
      have hfin : i0 = ⟨0, by omega⟩ := Fin.ext h0
      exact Or.inr (Or.inl ⟨rfl, by rw [hfin]⟩)
    · simp [h0] at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> first | (cases x <;> simp at h) | simp at h
  · simp at h
  · simp at h
  · simp at h
  · rename_i i₁ i₂
    by_cases heq : i₁.val = i₂.val
    · simp only [heq, ite_true, CState.A.injEq] at h
      have hfin : i₁ = i₂ := Fin.ext heq
      have hval : (i₁.val + 1) % m = i.val := by
        have := congrArg Fin.val h
        dsimp only at this
        rwa [← heq] at this
      exact Or.inr (Or.inr ⟨i₁, rfl, by rw [hfin], hval⟩)
    · simp [heq] at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h

theorem stepU_eq_B_cases {m n : Nat} (hm : 2 ≤ m) {ql qr : CState m n} {x : CSym m n} {j : Fin n}
    (h : stepU m n ql qr x = .B j) :
    (ql = .L ∧ qr = .L ∧ j.val = 0) ∨
    (ql = .A ⟨0, by omega⟩ ∧ qr = .L) ∨
    (∃ j' : Fin n, ql = .B j' ∧ qr = .B j' ∧ (j'.val + 1) % n = j.val) := by
  unfold stepU at h
  cases ql <;> cases qr <;> dsimp only at h
  · cases x <;> dsimp only at h
    · split at h <;> simp at h
    · rename_i j0
      by_cases h0 : j0.val = 0
      · simp only [h0, ite_true, CState.B.injEq] at h
        exact Or.inl ⟨rfl, rfl, by rw [← h]; exact h0⟩
      · simp [h0] at h
    · simp at h
    · simp at h
    · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> first | (cases x <;> simp at h) | simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rename_i i0
    by_cases h0 : i0.val = 0
    · simp only [h0, ite_true] at h
      have hfin : i0 = ⟨0, by omega⟩ := Fin.ext h0
      exact Or.inr (Or.inl ⟨by rw [hfin], rfl⟩)
    · simp [h0] at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rename_i j₁ j₂
    by_cases heq : j₁.val = j₂.val
    · simp only [heq, ite_true, CState.B.injEq] at h
      have hfin : j₁ = j₂ := Fin.ext heq
      have hval : (j₁.val + 1) % n = j.val := by
        have := congrArg Fin.val h
        dsimp only at this
        rwa [← heq] at this
      exact Or.inr (Or.inr ⟨j₁, rfl, by rw [hfin], hval⟩)
    · simp [heq] at h

theorem common_shape_path_congruence (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    {t₁ t₂ : Tree (CSym m n)} {i : Fin m} {j : Fin n}
    (hs : SameShape t₁ t₂) (h₁ : evalU m n t₁ = .A i) (h₂ : evalU m n t₂ = .B j) :
    ∀ p : Path, ValidPos t₁.shape p → IsLeafAt t₁.shape p →
      1 ≤ pathLen p ∧ (pathLen p - 1) % m = i.val ∧ (pathLen p - 1) % n = j.val := by
  induction t₁ generalizing t₂ i j with
  | leaf _ => simp [evalU] at h₁
  | node x₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [SameShape, Tree.shape] at hs
    | node x₂ l₂ r₂ =>
      simp only [SameShape, Tree.shape, Shape.node.injEq] at hs
      simp only [evalU] at h₁ h₂
      have hc1 := stepU_eq_A_cases hm h₁
      have hc2 := stepU_eq_B_cases hm h₂
      rcases hc1 with ⟨hl1, hr1, hi0⟩ | ⟨hl1, hr1⟩ | ⟨i', hl1, hr1, him⟩
      · have hll1 : l₁.shape = .leaf := (evalU_eq_L_iff_leaf m n l₁).mp hl1
        have hlr1 : r₁.shape = .leaf := (evalU_eq_L_iff_leaf m n r₁).mp hr1
        have hll2 : l₂.shape = .leaf := hs.1.symm.trans hll1
        have hlr2 : r₂.shape = .leaf := hs.2.symm.trans hlr1
        have hl2 : evalU m n l₂ = .L := (evalU_eq_L_iff_leaf m n l₂).mpr hll2
        have hr2 : evalU m n r₂ = .L := (evalU_eq_L_iff_leaf m n r₂).mpr hlr2
        rcases hc2 with ⟨_, _, hj0⟩ | ⟨hbad, _⟩ | ⟨_, hbad, _, _⟩
        · intro p _ hleaf
          cases p with
          | here => simp [Tree.shape, IsLeafAt] at hleaf
          | left p' =>
            simp only [Tree.shape, hll1, IsLeafAt] at hleaf
            cases p' <;> simp [IsLeafAt] at hleaf
            simp [pathLen, hi0, hj0]
          | right p' =>
            simp only [Tree.shape, hlr1, IsLeafAt] at hleaf
            cases p' <;> simp [IsLeafAt] at hleaf
            simp [pathLen, hi0, hj0]
        · rw [hl2] at hbad; simp at hbad
        · rw [hl2] at hbad; simp at hbad
      · have hll1 : l₁.shape = .leaf := (evalU_eq_L_iff_leaf m n l₁).mp hl1
        have hll2 : l₂.shape = .leaf := hs.1.symm.trans hll1
        have hl2 : evalU m n l₂ = .L := (evalU_eq_L_iff_leaf m n l₂).mpr hll2
        have hnr1 : r₁.shape ≠ .leaf := fun he => by
          have := (evalU_eq_L_iff_leaf m n r₁).mpr he; rw [hr1] at this; simp at this
        have hnr2 : r₂.shape ≠ .leaf := by rwa [← hs.2]
        have hr2ne : evalU m n r₂ ≠ .L := fun he =>
          hnr2 ((evalU_eq_L_iff_leaf m n r₂).mp he)
        rcases hc2 with ⟨_, hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, hbad, _, _⟩
        · exact absurd hbad hr2ne
        · rw [hl2] at hbad; simp at hbad
        · rw [hl2] at hbad; simp at hbad
      · have hnl1 : l₁.shape ≠ .leaf := fun he => by
          have := (evalU_eq_L_iff_leaf m n l₁).mpr he; rw [hl1] at this; simp at this
        have hnl2 : l₂.shape ≠ .leaf := by rwa [← hs.1]
        have hl2ne : evalU m n l₂ ≠ .L := fun he =>
          hnl2 ((evalU_eq_L_iff_leaf m n l₂).mp he)
        have hnr1 : r₁.shape ≠ .leaf := fun he => by
          have := (evalU_eq_L_iff_leaf m n r₁).mpr he; rw [hr1] at this; simp at this
        have hnr2 : r₂.shape ≠ .leaf := by rwa [← hs.2]
        have hr2ne : evalU m n r₂ ≠ .L := fun he =>
          hnr2 ((evalU_eq_L_iff_leaf m n r₂).mp he)
        rcases hc2 with ⟨hbad, _, _⟩ | ⟨_, hbad⟩ | ⟨j', hl2, hr2, hjn⟩
        · exact absurd hbad hl2ne
        · exact absurd hbad hr2ne
        · intro p hv hleaf
          cases p with
          | here => simp [Tree.shape, IsLeafAt] at hleaf
          | left p' =>
            simp only [Tree.shape, ValidPos] at hv
            simp only [Tree.shape, IsLeafAt] at hleaf
            obtain ⟨hpos, hm', hn'⟩ := ihl hs.1 hl1 hl2 p' hv hleaf
            have haddm : (pathLen p') % m = i.val := by
              have h1 : pathLen p' = (pathLen p' - 1) + 1 := by omega
              rw [h1, Nat.add_mod, hm', Nat.mod_eq_of_lt (by omega : 1 < m)]
              exact him
            have haddn : (pathLen p') % n = j.val := by
              have h1 : pathLen p' = (pathLen p' - 1) + 1 := by omega
              rw [h1, Nat.add_mod, hn', Nat.mod_eq_of_lt (by omega : 1 < n)]
              exact hjn
            simp only [pathLen, Nat.add_sub_cancel]
            exact ⟨by omega, haddm, haddn⟩
          | right p' =>
            simp only [Tree.shape, ValidPos] at hv
            simp only [Tree.shape, IsLeafAt] at hleaf
            obtain ⟨hpos, hm', hn'⟩ := ihr hs.2 hr1 hr2 p' hv hleaf
            have haddm : (pathLen p') % m = i.val := by
              have h1 : pathLen p' = (pathLen p' - 1) + 1 := by omega
              rw [h1, Nat.add_mod, hm', Nat.mod_eq_of_lt (by omega : 1 < m)]
              exact him
            have haddn : (pathLen p') % n = j.val := by
              have h1 : pathLen p' = (pathLen p' - 1) + 1 := by omega
              rw [h1, Nat.add_mod, hn', Nat.mod_eq_of_lt (by omega : 1 < n)]
              exact hjn
            simp only [pathLen, Nat.add_sub_cancel]
            exact ⟨by omega, haddm, haddn⟩

theorem target_pair_path_ge_mn (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : Coprime m n)
    {t₁ t₂ : Tree (CSym m n)} (hs : SameShape t₁ t₂)
    (h₁ : evalU m n t₁ = .A ⟨m - 1, by omega⟩)
    (h₂ : evalU m n t₂ = .B ⟨n - 1, by omega⟩) :
    ∀ p : Path, ValidPos t₁.shape p → IsLeafAt t₁.shape p →
      m * n ∣ pathLen p ∧ m * n ≤ pathLen p := by
  intro p hv hleaf
  obtain ⟨hpos, hmodm, hmodn⟩ := common_shape_path_congruence m n hm hn hs h₁ h₂ p hv hleaf
  dsimp only at hmodm hmodn
  have hdvdm : m ∣ pathLen p := by
    have hmod : pathLen p % m = 0 := by
      have h1 : pathLen p = (pathLen p - 1) + 1 := by omega
      rw [h1, Nat.add_mod, hmodm, Nat.mod_eq_of_lt (by omega : 1 < m)]
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hdvdn : n ∣ pathLen p := by
    have hmod : pathLen p % n = 0 := by
      have h1 : pathLen p = (pathLen p - 1) + 1 := by omega
      rw [h1, Nat.add_mod, hmodn, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hdvd : m * n ∣ pathLen p := coprime_mul_dvd hcop hdvdm hdvdn
  exact ⟨hdvd, Nat.le_of_dvd (by omega) hdvd⟩

/-! ## L3: Minimum HS, minimum size, and perfect binary tree witness -/

theorem min_depth_bounds (s : Shape) (d : Nat)
    (hd : ∀ p : Path, ValidPos s p → IsLeafAt s p → d ≤ pathLen p) :
    d ≤ s.hs ∧ 2 ^ (d + 1) ≤ s.size + 1 := by
  induction s generalizing d with
  | leaf =>
    have h0 := hd .here trivial trivial
    simp only [pathLen] at h0
    have : d = 0 := by omega
    subst this
    decide
  | node l r ihl ihr =>
    cases d with
    | zero =>
      simp only [Nat.zero_le, true_and, Shape.size]
      have : 2 ^ 1 = 2 := by decide
      omega
    | succ d' =>
      have hdl : ∀ p : Path, ValidPos l p → IsLeafAt l p → d' ≤ pathLen p := by
        intro p hv hl
        have h := hd (.left p) hv hl
        simp only [pathLen] at h
        omega
      have hdr : ∀ p : Path, ValidPos r p → IsLeafAt r p → d' ≤ pathLen p := by
        intro p hv hr
        have h := hd (.right p) hv hr
        simp only [pathLen] at h
        omega
      obtain ⟨hhl, hsl⟩ := ihl d' hdl
      obtain ⟨hhr, hsr⟩ := ihr d' hdr
      constructor
      · simp only [Shape.hs]
        exact hsStep_ge_of_le_both hhl hhr
      · simp only [Shape.size]
        have hstep : 2 ^ (d' + 1 + 1) = 2 ^ (d' + 1) * 2 := Nat.pow_succ 2 (d' + 1)
        omega

theorem target_pair_min_hs_and_size (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : Coprime m n)
    {t₁ t₂ : Tree (CSym m n)} (hs : SameShape t₁ t₂)
    (h₁ : evalU m n t₁ = .A ⟨m - 1, by omega⟩)
    (h₂ : evalU m n t₂ = .B ⟨n - 1, by omega⟩) :
    m * n ≤ t₁.shape.hs ∧ 2 ^ (m * n + 1) ≤ t₁.shape.size + 1 := by
  exact min_depth_bounds t₁.shape (m * n)
    (fun p hv hl => (target_pair_path_ge_mn m n hm hn hcop hs h₁ h₂ p hv hl).2)

def perfectTreeA (m n : Nat) (hm : 0 < m) : Nat → Tree (CSym m n)
  | 0 => .leaf .cD
  | 1 => .node (.cA ⟨0, hm⟩) (.leaf .cD) (.leaf .cD)
  | k + 2 => .node .cD (perfectTreeA m n hm (k + 1)) (perfectTreeA m n hm (k + 1))

def perfectTreeB (m n : Nat) (hn : 0 < n) : Nat → Tree (CSym m n)
  | 0 => .leaf .cD
  | 1 => .node (.cB ⟨0, hn⟩) (.leaf .cD) (.leaf .cD)
  | k + 2 => .node .cD (perfectTreeB m n hn (k + 1)) (perfectTreeB m n hn (k + 1))

theorem perfectTreeA_shape (m n : Nat) (hm : 0 < m) (k : Nat) :
    (perfectTreeA m n hm k).shape = perfectShape k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [perfectTreeA, Tree.shape, perfectShape, ih]

theorem perfectTreeB_shape (m n : Nat) (hn : 0 < n) (k : Nat) :
    (perfectTreeB m n hn k).shape = perfectShape k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [perfectTreeB, Tree.shape, perfectShape, ih]

theorem perfectTreeA_evalU (m n : Nat) (hm : 2 ≤ m) (k : Nat) :
    evalU m n (perfectTreeA m n (by omega) (k + 1)) =
      .A ⟨k % m, Nat.mod_lt _ (by omega)⟩ := by
  induction k with
  | zero => simp [perfectTreeA, evalU, stepU]
  | succ k ih =>
    simp only [perfectTreeA, evalU, ih, stepU, ite_true, CState.A.injEq]
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]

theorem perfectTreeB_evalU (m n : Nat) (hn : 2 ≤ n) (k : Nat) :
    evalU m n (perfectTreeB m n (by omega) (k + 1)) =
      .B ⟨k % n, Nat.mod_lt _ (by omega)⟩ := by
  induction k with
  | zero => simp [perfectTreeB, evalU, stepU]
  | succ k ih =>
    simp only [perfectTreeB, evalU, ih, stepU, ite_true, CState.B.injEq]
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]

private theorem mul_pred_mod_left (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (m * n - 1) % m = m - 1 := by
  have hpos : 1 ≤ m * n := Nat.mul_le_mul (by omega : 1 ≤ m) (by omega : 1 ≤ n)
  have heq : m * n - 1 = m * (n - 1) + (m - 1) := by
    have : m * n = m * (n - 1) + m := by
      calc m * n = m * ((n - 1) + 1) := by congr 1; omega
      _ = m * (n - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem mul_pred_mod_right (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (m * n - 1) % n = n - 1 := by
  rw [Nat.mul_comm]
  exact mul_pred_mod_left n m hn hm

theorem perfect_achieves_target (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let tA := perfectTreeA m n (by omega) (m * n)
    let tB := perfectTreeB m n (by omega) (m * n)
    SameShape tA tB ∧ tA.shape.hs = m * n ∧ tA.shape.size + 1 = 2 ^ (m * n + 1) ∧
    evalU m n tA = .A ⟨m - 1, by omega⟩ ∧ evalU m n tB = .B ⟨n - 1, by omega⟩ := by
  have hpos : 1 ≤ m * n := Nat.mul_le_mul (by omega : 1 ≤ m) (by omega : 1 ≤ n)
  have hmn : m * n = (m * n - 1) + 1 := by omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [SameShape, perfectTreeA_shape, perfectTreeB_shape]
  · simp [perfectTreeA_shape, perfectShape_hs]
  · simp [perfectTreeA_shape, perfectShape_size]
  · show evalU m n (perfectTreeA m n (by omega) (m * n)) = .A ⟨m - 1, by omega⟩
    rw [hmn, perfectTreeA_evalU m n hm (m * n - 1)]
    congr 1; exact Fin.ext (mul_pred_mod_left m n hm hn)
  · show evalU m n (perfectTreeB m n (by omega) (m * n)) = .B ⟨n - 1, by omega⟩
    rw [hmn, perfectTreeB_evalU m n hn (m * n - 1)]
    congr 1; exact Fin.ext (mul_pred_mod_right m n hm hn)

/-! ## L4: Low-HS answer table bound (<= 4 distinct tables) -/

private theorem stepU_D_left (m n : Nat) (qr : CState m n) (x : CSym m n) :
    stepU m n .D qr x = .D := by
  cases qr <;> rfl

private theorem stepU_Y_right_eq_D (m n : Nat) (ql : CState m n) (x : CSym m n) :
    stepU m n ql .Y x = .D := by
  cases ql <;> dsimp only [stepU] <;>
    first | rfl | (split <;> rfl)

private theorem stepU_D_right_eq_D (m n : Nat) (ql : CState m n) (x : CSym m n) :
    stepU m n ql .D x = .D := by
  cases ql <;> dsimp only [stepU] <;>
    first | rfl | (split <;> rfl)

private theorem stepU_Y_left_eq_Y_iff (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (qr : CState m n) (x : CSym m n) :
    stepU m n .Y qr x = .Y ↔
      qr = .A ⟨m - 1, by omega⟩ ∨ qr = .B ⟨n - 1, by omega⟩ := by
  cases qr <;> simp [stepU, isTargetA, isTargetB]
  · rename_i i
    constructor
    · intro h
      exact Fin.ext (by dsimp only; omega)
    · intro h
      have hv : i.val + 1 = m := by rw [h]; dsimp only; omega
      simp [hv]
  · rename_i j
    constructor
    · intro h
      exact Fin.ext (by dsimp only; omega)
    · intro h
      have hv : j.val + 1 = n := by rw [h]; dsimp only; omega
      simp [hv]

theorem evalM_Y_or_D (m n : Nat) (t : Tree (CSym m n)) (p : Path) :
    evalM m n t p = .Y ∨ evalM m n t p = .D := by
  induction t generalizing p with
  | leaf _ => exact Or.inr rfl
  | node x l r ihl ihr =>
    cases p with
    | here =>
      simp only [evalM, stepM]
      cases evalU m n l <;> cases evalU m n r <;> dsimp only
      all_goals first | exact Or.inr rfl | (split <;> simp)
    | left p' =>
      simp only [evalM]
      rcases ihl p' with hY | hD
      · rw [hY]
        cases evalU m n r <;> dsimp only [stepU] <;>
          first | exact Or.inr rfl | (split <;> simp)
      · rw [hD, stepU_D_left]; exact Or.inr rfl
    | right p' =>
      simp only [evalM]
      rcases ihr p' with hY | hD
      · rw [hY, stepU_Y_right_eq_D]; exact Or.inr rfl
      · rw [hD, stepU_D_right_eq_D]; exact Or.inr rfl

theorem evalM_right_eq_D (m n : Nat) (t : Tree (CSym m n)) (p : Path) :
    match t with
    | .leaf _ => evalM m n t (.right p) = .D
    | .node _ _ _ => evalM m n t (.right p) = .D := by
  cases t with
  | leaf _ => rfl
  | node x l r =>
    simp only [evalM]
    rcases evalM_Y_or_D m n r p with hY | hD
    · rw [hY, stepU_Y_right_eq_D]
    · rw [hD, stepU_D_right_eq_D]

def extractSpine : Path → Option Nat
  | .here => some 0
  | .left p => (extractSpine p).map (· + 1)
  | .right _ => none

theorem extractSpine_eq_some_iff (p : Path) (k : Nat) :
    extractSpine p = some k ↔ p = spinePath k := by
  induction p generalizing k with
  | here =>
    cases k <;> simp [extractSpine, spinePath]
  | left p ih =>
    cases k with
    | zero => simp [extractSpine, spinePath]
    | succ k' =>
      simp only [extractSpine, spinePath, Path.left.injEq]
      cases hs : extractSpine p with
      | none =>
        simp only [Option.map, false_iff, reduceCtorEq]
        intro hp
        have := (ih k').mpr hp
        rw [hs] at this; simp at this
      | some a =>
        simp only [Option.map, Option.some.injEq]
        constructor
        · intro heq
          have : a = k' := by omega
          subst this
          exact (ih a).mp hs
        · intro hp
          have ha := (ih k').mpr hp
          rw [hs] at ha
          have : a = k' := Option.some.inj ha
          omega
  | right _ =>
    cases k <;> simp [extractSpine, spinePath]

theorem evalM_eq_Y_imp_spine (m n : Nat) (t : Tree (CSym m n)) (p : Path)
    (h : evalM m n t p = .Y) : ∃ k : Nat, p = spinePath k := by
  induction t generalizing p with
  | leaf _ => simp [evalM] at h
  | node x l r ihl _ =>
    cases p with
    | here => exact ⟨0, rfl⟩
    | left p' =>
      simp only [evalM] at h
      rcases evalM_Y_or_D m n l p' with hY | hD
      · obtain ⟨k, rfl⟩ := ihl p' hY
        exact ⟨k + 1, rfl⟩
      · rw [hD, stepU_D_left] at h; simp at h
    | right p' =>
      have hd := evalM_right_eq_D m n (.node x l r) p'
      dsimp only at hd
      rw [hd] at h; simp at h

theorem evalM_eq_Y_imp_evalU_W (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (t : Tree (CSym m n)) (p : Path) (h : evalM m n t p = .Y) :
    evalU m n t = .W := by
  induction t generalizing p with
  | leaf _ => simp [evalM] at h
  | node x l r ihl _ =>
    cases p with
    | here =>
      simp only [evalM, stepM] at h
      cases hl : evalU m n l <;> cases hr : evalU m n r <;> simp [hl, hr] at h
      rename_i j
      simp only [evalU, hl, hr, stepU]
      by_cases ht : isTargetB j = true
      · simp [ht]
      · simp [ht] at h
    | left p' =>
      simp only [evalM] at h
      rcases evalM_Y_or_D m n l p' with hY | hD
      · have hW := ihl p' hY
        rw [hY] at h
        have hrAB := (stepU_Y_left_eq_Y_iff m n hm hn (evalU m n r) x).mp h
        simp only [evalU, hW]
        rcases hrAB with hA | hB
        · rw [hA]; simp [stepU, isTargetA]; omega
        · rw [hB]; simp [stepU, isTargetB]; omega
      · rw [hD, stepU_D_left] at h; simp at h
    | right p' =>
      have hd := evalM_right_eq_D m n (.node x l r) p'
      dsimp only at hd
      rw [hd] at h; simp at h

theorem evalU_eq_Y_imp_evalM_D (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (t : Tree (CSym m n)) (p : Path) (h : evalU m n t = .Y) :
    evalM m n t p = .D := by
  rcases evalM_Y_or_D m n t p with hY | hD
  · have hW := evalM_eq_Y_imp_evalU_W m n hm hn t p hY
    rw [h] at hW; simp at hW
  · exact hD

private theorem stepU_eq_W_cases {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ql qr : CState m n} {x : CSym m n} (h : stepU m n ql qr x = .W) :
    (ql = .L ∧ qr = .L) ∨
    (ql = .W ∧ (qr = .A ⟨m - 1, by omega⟩ ∨ qr = .B ⟨n - 1, by omega⟩)) := by
  unfold stepU at h
  cases ql <;> cases qr <;> dsimp only at h
  · exact Or.inl ⟨rfl, rfl⟩
  · simp at h
  · simp at h
  · simp at h
  · split at h
    · cases x <;> simp at h
    · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rename_i r
    by_cases ht : isTargetA r = true
    · simp only [isTargetA, decide_eq_true_eq] at ht
      have hrv : r.val = m - 1 := by omega
      exact Or.inr ⟨rfl, Or.inl (congrArg CState.A (Fin.ext hrv))⟩
    · simp [ht] at h
  · rename_i r
    by_cases ht : isTargetB r = true
    · simp only [isTargetB, decide_eq_true_eq] at ht
      have hrv : r.val = n - 1 := by omega
      exact Or.inr ⟨rfl, Or.inr (congrArg CState.B (Fin.ext hrv))⟩
    · simp [ht] at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h
    · cases x <;> simp at h
    · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · split at h <;> simp at h

theorem evalU_eq_W_spine_structure (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (t : Tree (CSym m n)) (hW : evalU m n t = .W) :
    ∀ k : Nat, k + 1 < leftDepth t.shape →
      ∃ l r : Tree (CSym m n),
        leftTreeAt t k = some l ∧ rightTreeAt t k = some r ∧
        evalU m n l = .W ∧
        (evalU m n r = .A ⟨m - 1, by omega⟩ ∨ evalU m n r = .B ⟨n - 1, by omega⟩) := by
  induction t with
  | leaf _ => simp [evalU] at hW
  | node x l r ihl _ =>
    intro k hk
    simp only [Tree.shape, leftDepth] at hk
    have hc := stepU_eq_W_cases hm hn (by simpa [evalU] using hW)
    rcases hc with ⟨hl, hr⟩ | ⟨hlW, hrAB⟩
    · have hll : l.shape = .leaf := (evalU_eq_L_iff_leaf m n l).mp hl
      simp [hll, leftDepth] at hk
    · cases k with
      | zero => exact ⟨l, r, rfl, rfl, hlW, hrAB⟩
      | succ k' => exact ihl hlW k' (by omega)

theorem evalM_spine_eq_Y_iff_of_evalU_W (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (t : Tree (CSym m n)) (hW : evalU m n t = .W) (k : Nat) :
    evalM m n t (spinePath k) = .Y ↔
      ∃ r : Tree (CSym m n), rightTreeAt t k = some r ∧
        evalU m n r = .B ⟨n - 1, by omega⟩ := by
  induction t generalizing k with
  | leaf _ => simp [evalU] at hW
  | node x l r ihl _ =>
    have hc := stepU_eq_W_cases hm hn (by simpa [evalU] using hW)
    cases k with
    | zero =>
      simp only [spinePath, evalM, rightTreeAt, Option.some.injEq, exists_eq_left']
      rcases hc with ⟨hl, hr⟩ | ⟨hlW, _⟩
      · simp [hl, hr, stepM]
      · simp only [hlW, stepM, isTargetB]
        cases hrval : evalU m n r <;> simp
        rename_i j
        constructor
        · intro h
          simp only [decide_eq_true_eq] at h
          exact Fin.ext (by dsimp only; omega)
        · intro h
          have hv : j.val + 1 = n := by rw [h]; dsimp only; omega
          simp [hv]
    | succ k' =>
      simp only [spinePath, evalM, rightTreeAt]
      rcases hc with ⟨hl, hr⟩ | ⟨hlW, hrAB⟩
      · have hll : l.shape = .leaf := (evalU_eq_L_iff_leaf m n l).mp hl
        cases l with
        | leaf _ =>
          simp only [evalM, rightTreeAt]
          constructor
          · intro h; rw [stepU_D_left] at h; simp at h
          · rintro ⟨_, h, _⟩; simp at h
        | node _ _ _ => simp [Tree.shape] at hll
      · have hiff : stepU m n (evalM m n l (spinePath k')) (evalU m n r) x = .Y ↔
            evalM m n l (spinePath k') = .Y := by
          rcases evalM_Y_or_D m n l (spinePath k') with hY | hD
          · rw [hY]
            have hstep := (stepU_Y_left_eq_Y_iff m n hm hn (evalU m n r) x).mpr hrAB
            simp [hstep]
          · rw [hD, stepU_D_left]
        rw [hiff]
        exact ihl hlW k'

def shapeCanA (m n : Nat) (hm : 2 ≤ m) (s : Shape) : Prop :=
  ∃ u : Tree (CSym m n), u.shape = s ∧ evalU m n u = .A ⟨m - 1, by omega⟩

def shapeCanB (m n : Nat) (hn : 2 ≤ n) (s : Shape) : Prop :=
  ∃ u : Tree (CSym m n), u.shape = s ∧ evalU m n u = .B ⟨n - 1, by omega⟩

def shapeIsAmbig (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) (s : Shape) : Prop :=
  shapeCanA m n hm s ∧ shapeCanB m n hn s

def shapeIsOnlyB (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) (s : Shape) : Prop :=
  shapeCanB m n hn s ∧ ¬ shapeCanA m n hm s

theorem shapeIsAmbig_hs_ge_mn (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : Coprime m n) {s : Shape} (ha : shapeIsAmbig m n hm hn s) :
    m * n ≤ s.hs := by
  obtain ⟨⟨uA, hsA, hvA⟩, ⟨uB, hsB, hvB⟩⟩ := ha
  have hs : SameShape uA uB := hsA.trans hsB.symm
  have h := (target_pair_min_hs_and_size m n hm hn hcop hs hvA hvB).1
  rwa [hsA] at h

private theorem rightSiblingAt_le_hs (s : Shape) (k : Nat) {rk : Shape}
    (h : rightSiblingAt s k = some rk) : rk.hs ≤ s.hs := by
  induction s generalizing k with
  | leaf => simp [rightSiblingAt] at h
  | node l r ihl _ =>
    cases k with
    | zero =>
      simp only [rightSiblingAt, Option.some.injEq] at h
      subst h
      exact hsStep_ge_right l.hs r.hs
    | succ k' =>
      exact Nat.le_trans (ihl k' h) (hsStep_ge_left l.hs r.hs)

theorem rightSiblingAt_hs_pair_bound (s : Shape) {j₁ j₂ : Nat} {r₁ r₂ : Shape}
    (hlt : j₁ < j₂) (h₁ : rightSiblingAt s j₁ = some r₁) (h₂ : rightSiblingAt s j₂ = some r₂)
    {d : Nat} (hd₁ : d ≤ r₁.hs) (hd₂ : d ≤ r₂.hs) :
    d + 1 ≤ s.hs := by
  induction s generalizing j₁ j₂ with
  | leaf => simp [rightSiblingAt] at h₁
  | node l r ihl _ =>
    cases j₁ with
    | zero =>
      simp only [rightSiblingAt, Option.some.injEq] at h₁
      subst h₁
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        simp only [rightSiblingAt] at h₂
        have hlge : d ≤ l.hs := Nat.le_trans hd₂ (rightSiblingAt_le_hs l j₂' h₂)
        simp only [Shape.hs]
        exact hsStep_ge_of_le_both hlge hd₁
    | succ j₁' =>
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        simp only [rightSiblingAt] at h₁ h₂
        have hih := ihl (by omega) h₁ h₂
        simp only [Shape.hs]
        exact Nat.le_trans hih (hsStep_ge_left l.hs r.hs)

theorem hs_le_mn_at_most_one_ambig (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : Coprime m n) {s : Shape} (hhs : s.hs ≤ m * n)
    {j₁ j₂ : Nat} {r₁ r₂ : Shape}
    (h₁ : rightSiblingAt s j₁ = some r₁) (h₂ : rightSiblingAt s j₂ = some r₂)
    (ha₁ : shapeIsAmbig m n hm hn r₁) (ha₂ : shapeIsAmbig m n hm hn r₂) :
    j₁ = j₂ := by
  by_cases heq : j₁ = j₂
  · exact heq
  · have hd₁ := shapeIsAmbig_hs_ge_mn m n hm hn hcop ha₁
    have hd₂ := shapeIsAmbig_hs_ge_mn m n hm hn hcop ha₂
    by_cases hlt : j₁ < j₂
    · have := rightSiblingAt_hs_pair_bound s hlt h₁ h₂ hd₁ hd₂
      omega
    · have := rightSiblingAt_hs_pair_bound s (by omega) h₂ h₁ hd₂ hd₁
      omega

theorem rightTreeAt_shape {α : Type} (t : Tree α) (k : Nat) {r : Tree α}
    (h : rightTreeAt t k = some r) :
    rightSiblingAt t.shape k = some r.shape := by
  induction t generalizing k with
  | leaf _ => simp [rightTreeAt] at h
  | node _ l tr ihl _ =>
    cases k with
    | zero =>
      simp only [rightTreeAt, Option.some.injEq] at h
      subst h; rfl
    | succ k' => exact ihl k' h

theorem rightSiblingAt_none_of_ge (s : Shape) (k : Nat) (hge : leftDepth s ≤ k) :
    rightSiblingAt s k = none := by
  induction s generalizing k with
  | leaf => rfl
  | node l _ ihl _ =>
    cases k with
    | zero => simp [leftDepth] at hge
    | succ k' =>
      simp only [leftDepth] at hge
      exact ihl k' (by omega)

theorem rightTreeAt_lt_leftDepth {α : Type} (t : Tree α) (k : Nat) {r : Tree α}
    (h : rightTreeAt t k = some r) : k < leftDepth t.shape := by
  induction t generalizing k with
  | leaf _ => simp [rightTreeAt] at h
  | node _ l _ ihl _ =>
    cases k with
    | zero => simp [Tree.shape, leftDepth]
    | succ k' =>
      simp only [Tree.shape, leftDepth]
      have := ihl k' h
      omega

def ansTable (m n : Nat) (t : Tree (CSym m n)) : Option Path → Bool
  | none => outState (evalU m n t)
  | some p => outState (evalM m n t p)

open Classical in
noncomputable def spineTable (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (s : Shape) (extra : Option Nat) : Option Path → Bool
  | none => false
  | some p =>
    match extractSpine p with
    | none => false
    | some k =>
      match rightSiblingAt s k with
      | none => false
      | some rk => decide (shapeIsOnlyB m n hm hn rk) || decide (extra = some k)

theorem rightTreeAt_eq_of_shape_eq {α : Type} (t : Tree α) (k : Nat) {rk : Shape}
    (h : rightSiblingAt t.shape k = some rk) :
    ∃ r : Tree α, rightTreeAt t k = some r ∧ r.shape = rk := by
  induction t generalizing k with
  | leaf _ => simp [Tree.shape, rightSiblingAt] at h
  | node _ l tr ihl _ =>
    cases k with
    | zero =>
      simp only [Tree.shape, rightSiblingAt, Option.some.injEq] at h
      exact ⟨tr, rfl, h⟩
    | succ k' => exact ihl k' h

private theorem evalU_eq_W_last_right_leaf (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (t : Tree (CSym m n)) (hW : evalU m n t = .W)
    (k : Nat) (hk : k + 1 = leftDepth t.shape) :
    rightSiblingAt t.shape k = some .leaf := by
  induction t generalizing k with
  | leaf _ => simp [evalU] at hW
  | node _ l r ihl _ =>
    have hc := stepU_eq_W_cases hm hn (by simpa [evalU] using hW)
    rcases hc with ⟨hl, hr⟩ | ⟨hlW, _⟩
    · have hll := (evalU_eq_L_iff_leaf m n l).mp hl
      have hlr := (evalU_eq_L_iff_leaf m n r).mp hr
      cases k with
      | zero => simp [Tree.shape, rightSiblingAt, hlr]
      | succ k' => simp [Tree.shape, hll, leftDepth] at hk
    · cases k with
      | zero =>
        simp only [Tree.shape, leftDepth] at hk
        have hll : l.shape = .leaf := by
          cases l with
          | leaf _ => rfl
          | node _ _ _ => simp [Tree.shape, leftDepth] at hk
        have := (evalU_eq_L_iff_leaf m n l).mpr hll
        rw [this] at hlW; simp at hlW
      | succ k' =>
        simp only [Tree.shape, leftDepth] at hk
        exact ihl hlW k' (by omega)

private theorem ansTable_eq_spineTable (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (s : Shape) (t : Tree (CSym m n)) (ht : t.shape = s) (hW : evalU m n t = .W)
    (extra : Option Nat)
    (hmatch : ∀ k rk, rightSiblingAt s k = some rk →
      ((∃ r, rightTreeAt t k = some r ∧ evalU m n r = .B ⟨n - 1, by omega⟩) ↔
       (shapeIsOnlyB m n hm hn rk ∨ extra = some k))) :
    ansTable m n t = spineTable m n hm hn s extra := by
  open Classical in
  funext o
  cases o with
  | none => simp [ansTable, hW, outState, spineTable]
  | some p =>
    dsimp only [ansTable, spineTable]
    cases hsp : extractSpine p with
    | none =>
      have hneY : evalM m n t p ≠ .Y := fun heY => by
        obtain ⟨k, rfl⟩ := evalM_eq_Y_imp_spine m n t p heY
        have := (extractSpine_eq_some_iff (spinePath k) k).mpr rfl
        rw [hsp] at this; simp at this
      rcases evalM_Y_or_D m n t p with hY' | hD'
      · exact absurd hY' hneY
      · simp [hD', outState]
    | some k =>
      have hp_eq := (extractSpine_eq_some_iff p k).mp hsp
      subst hp_eq
      have hiff := evalM_spine_eq_Y_iff_of_evalU_W m n hm hn t hW k
      cases hsib : rightSiblingAt s k with
      | none =>
        have hneY : evalM m n t (spinePath k) ≠ .Y := fun heY => by
          obtain ⟨r, hr, _⟩ := hiff.mp heY
          have hrs := rightTreeAt_shape t k hr
          rw [ht, hsib] at hrs; simp at hrs
        rcases evalM_Y_or_D m n t (spinePath k) with hY' | hD'
        · exact absurd hY' hneY
        · simp [hD', outState, hsib]
      | some rk =>
        have hcond : evalM m n t (spinePath k) = .Y ↔
            (shapeIsOnlyB m n hm hn rk ∨ extra = some k) :=
          hiff.trans (hmatch k rk hsib)
        rcases evalM_Y_or_D m n t (spinePath k) with hY' | hD'
        · have hrhs := hcond.mp hY'
          rcases hrhs with hb | hx
          · simp [hY', outState, hsib, hb]
          · simp [hY', outState, hsib, hx]
        · have hne : evalM m n t (spinePath k) ≠ .Y := by rw [hD']; simp
          have hnrhs : ¬ (shapeIsOnlyB m n hm hn rk ∨ extra = some k) := fun h => hne (hcond.mpr h)
          have hnb : ¬ shapeIsOnlyB m n hm hn rk := fun h => hnrhs (Or.inl h)
          have hnx : extra ≠ some k := fun h => hnrhs (Or.inr h)
          simp [hD', outState, hsib, hnb, hnx]

theorem ansTable_tetrachotomy (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : Coprime m n) (s : Shape) (hhs : s.hs ≤ m * n) :
    ∃ f0 f1 f2 f3 : Option Path → Bool,
      ∀ t : Tree (CSym m n), t.shape = s →
        ansTable m n t = f0 ∨ ansTable m n t = f1 ∨
        ansTable m n t = f2 ∨ ansTable m n t = f3 := by
  open Classical in
  let f0 : Option Path → Bool := fun _ => false
  let f1 : Option Path → Bool := fun o => match o with | none => true | some _ => false
  let f2 : Option Path → Bool := spineTable m n hm hn s none
  let extra : Option Nat :=
    if h : ∃ j r, rightSiblingAt s j = some r ∧ shapeIsAmbig m n hm hn r
    then some (Classical.choose h)
    else none
  let f3 : Option Path → Bool := spineTable m n hm hn s extra
  refine ⟨f0, f1, f2, f3, ?_⟩
  intro t ht
  by_cases hY : evalU m n t = .Y
  · right; left
    funext o
    cases o with
    | none => simp [ansTable, hY, outState, f1]
    | some p => simp [ansTable, evalU_eq_Y_imp_evalM_D m n hm hn t p hY, outState, f1]
  · by_cases hM : ∃ p, evalM m n t p = .Y
    · obtain ⟨p0, hp0⟩ := hM
      have hW : evalU m n t = .W := evalM_eq_Y_imp_evalU_W m n hm hn t p0 hp0
      have hstruct := evalU_eq_W_spine_structure m n hm hn t hW
      have hleaf_not_B : ¬ shapeCanB m n hn .leaf := by
        rintro ⟨u, hu, he⟩
        have := (evalU_eq_L_iff_leaf m n u).mpr hu
        rw [this] at he; simp at he
      have hnon_ambig_match : ∀ k rk, rightSiblingAt s k = some rk → ¬ shapeIsAmbig m n hm hn rk →
          ((∃ r, rightTreeAt t k = some r ∧ evalU m n r = .B ⟨n - 1, by omega⟩) ↔
           shapeIsOnlyB m n hm hn rk) := by
        intro k rk hsib hnamb
        constructor
        · rintro ⟨r, hr, hrB⟩
          have hrs : r.shape = rk := (Option.some.inj (hsib.symm.trans (ht ▸ rightTreeAt_shape t k hr))).symm
          have hcanB : shapeCanB m n hn rk := ⟨r, hrs, hrB⟩
          exact ⟨hcanB, fun hcanA => hnamb ⟨hcanA, hcanB⟩⟩
        · intro honlyB
          by_cases hlt : k + 1 < leftDepth s
          · obtain ⟨_, r, _, hr, _, hAB⟩ := hstruct k (by rwa [ht])
            have hrs : r.shape = rk := (Option.some.inj (hsib.symm.trans (ht ▸ rightTreeAt_shape t k hr))).symm
            rcases hAB with hA | hB
            · exact absurd ⟨r, hrs, hA⟩ honlyB.2
            · exact ⟨r, hr, hB⟩
          · by_cases heqlast : k + 1 = leftDepth s
            · have hls := evalU_eq_W_last_right_leaf m n hm hn t hW k (by rwa [ht])
              rw [ht, hsib] at hls
              have hrl : rk = .leaf := Option.some.inj hls
              subst hrl; exact absurd honlyB.1 hleaf_not_B
            · have := rightSiblingAt_none_of_ge s k (by omega)
              rw [hsib] at this; simp at this
      by_cases hex : ∃ j r, rightSiblingAt s j = some r ∧ shapeIsAmbig m n hm hn r
      · let jStar := Classical.choose hex
        obtain ⟨rStar, hrStar_sib, hrStar_amb⟩ := Classical.choose_spec hex
        have hextra_eq : extra = some jStar := by dsimp only [extra]; rw [dif_pos hex]
        have hjStar_lt : jStar + 1 < leftDepth s := by
          by_cases hge : leftDepth s ≤ jStar
          · have := rightSiblingAt_none_of_ge s jStar hge
            rw [hrStar_sib] at this; simp at this
          · by_cases heqlast : jStar + 1 = leftDepth s
            · have hls := evalU_eq_W_last_right_leaf m n hm hn t hW jStar (by rwa [ht])
              rw [ht, hrStar_sib] at hls
              have hrl : rStar = .leaf := Option.some.inj hls
              subst hrl; exact absurd hrStar_amb.2 hleaf_not_B
            · omega
        obtain ⟨_, rTreeStar, _, hrTreeStar, _, hAB_star⟩ := hstruct jStar (by rwa [ht])
        rcases hAB_star with hA_star | hB_star
        · right; right; left
          refine ansTable_eq_spineTable m n hm hn s t ht hW none ?_
          intro k rk hsib
          simp only [reduceCtorEq, or_false]
          by_cases heqj : k = jStar
          · subst heqj
            have hreq : rk = rStar := Option.some.inj (hsib.symm.trans hrStar_sib)
            subst hreq
            constructor
            · rintro ⟨r, hr, hrB⟩
              have : r = rTreeStar := Option.some.inj (hr.symm.trans hrTreeStar)
              subst this; rw [hA_star] at hrB; simp at hrB
            · intro honlyB; exact absurd hrStar_amb.1 honlyB.2
          · have hnamb : ¬ shapeIsAmbig m n hm hn rk := fun ha =>
              heqj (hs_le_mn_at_most_one_ambig m n hm hn hcop hhs hsib hrStar_sib ha hrStar_amb)
            exact hnon_ambig_match k rk hsib hnamb
        · right; right; right
          refine ansTable_eq_spineTable m n hm hn s t ht hW extra ?_
          intro k rk hsib
          rw [hextra_eq]
          by_cases heqj : k = jStar
          · subst heqj
            constructor
            · intro _; exact Or.inr rfl
            · intro _; exact ⟨rTreeStar, hrTreeStar, hB_star⟩
          · have hnamb : ¬ shapeIsAmbig m n hm hn rk := fun ha =>
              heqj (hs_le_mn_at_most_one_ambig m n hm hn hcop hhs hsib hrStar_sib ha hrStar_amb)
            have hneq : some jStar ≠ some k := fun h => heqj (Option.some.inj h).symm
            simpa [hneq] using hnon_ambig_match k rk hsib hnamb
      · right; right; left
        refine ansTable_eq_spineTable m n hm hn s t ht hW none ?_
        intro k rk hsib
        simp only [reduceCtorEq, or_false]
        exact hnon_ambig_match k rk hsib (fun ha => hex ⟨k, rk, hsib, ha⟩)
    · left
      funext o
      cases o with
      | none =>
        simp only [ansTable, f0]
        cases hu : evalU m n t <;> simp_all [outState]
      | some p =>
        rcases evalM_Y_or_D m n t p with hY' | hD'
        · exact absurd ⟨p, hY'⟩ hM
        · simp [ansTable, hD', outState, f0]

theorem low_hs_distinct_tables_le_4 (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : Coprime m n) (s : Shape) (hhs : s.hs ≤ m * n)
    (t₁ t₂ t₃ t₄ t₅ : Tree (CSym m n))
    (hs1 : t₁.shape = s) (hs2 : t₂.shape = s) (hs3 : t₃.shape = s)
    (hs4 : t₄.shape = s) (hs5 : t₅.shape = s) :
    let a := ansTable m n
    a t₁ = a t₂ ∨ a t₁ = a t₃ ∨ a t₁ = a t₄ ∨ a t₁ = a t₅ ∨
    a t₂ = a t₃ ∨ a t₂ = a t₄ ∨ a t₂ = a t₅ ∨
    a t₃ = a t₄ ∨ a t₃ = a t₅ ∨ a t₄ = a t₅ := by
  obtain ⟨f0, f1, f2, f3, hall⟩ := ansTable_tetrachotomy m n hm hn hcop s hhs
  have h1 := hall t₁ hs1
  have h2 := hall t₂ hs2
  have h3 := hall t₃ hs3
  have h4 := hall t₄ hs4
  have h5 := hall t₅ hs5
  rcases h1 with e1 | e1 | e1 | e1 <;>
  rcases h2 with e2 | e2 | e2 | e2 <;>
  rcases h3 with e3 | e3 | e3 | e3 <;>
  rcases h4 with e4 | e4 | e4 | e4 <;>
  rcases h5 with e5 | e5 | e5 | e5 <;>
  simp_all

/-! ## L5: High-HS (<= mn + 1) INDEX encoding -/

def getBit : List Bool → Nat → Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, k + 1 => getBit bs k

theorem getBit_ext {bs₁ bs₂ : List Bool} (hlen : bs₁.length = bs₂.length)
    (h : ∀ k, k < bs₁.length → getBit bs₁ k = getBit bs₂ k) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 := h 0 (by simp)
      simp only [getBit, Option.some.injEq] at h0
      subst h0
      rw [ih hlen (fun k hk => h (k + 1) (by simp; omega))]

private theorem getBit_some_of_lt (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    ∃ b : Bool, getBit bs k = some b := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => exact ⟨b, rfl⟩
    | succ k' =>
      simp only [List.length_cons] at hk
      exact ih k' (by omega)

def witnessW (m n : Nat) : Tree (CSym m n) :=
  .node .cW (.leaf .cD) (.leaf .cD)

def encodeTree (m n : Nat) (TA TB : Tree (CSym m n)) : List Bool → Tree (CSym m n)
  | [] => witnessW m n
  | b :: bs => .node .cD (encodeTree m n TA TB bs) (if b then TB else TA)

theorem encodeTree_sameShape (m n : Nat) (TA TB : Tree (CSym m n))
    (hsh : TA.shape = TB.shape) {bs₁ bs₂ : List Bool}
    (hlen : bs₁.length = bs₂.length) :
    (encodeTree m n TA TB bs₁).shape = (encodeTree m n TA TB bs₂).shape := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [encodeTree, Tree.shape, ih hlen]
      cases b₁ <;> cases b₂ <;> simp [hsh]

theorem encodeTree_size (m n : Nat) (TA TB : Tree (CSym m n))
    (hsh : TA.shape = TB.shape) (hsz : TA.shape.size + 1 = 2 ^ (m * n + 1))
    (bs : List Bool) :
    (encodeTree m n TA TB bs).shape.size = 3 + bs.length * 2 ^ (m * n + 1) := by
  induction bs with
  | nil => simp [encodeTree, witnessW, Tree.shape, Shape.size]
  | cons b bs ih =>
    simp only [encodeTree, Tree.shape, Shape.size, List.length_cons, ih]
    have hbr : (if b then TB else TA).shape.size = TA.shape.size := by
      cases b <;> simp [hsh]
    rw [hbr, Nat.add_mul, Nat.one_mul]
    omega

theorem encodeTree_hs_le (m n : Nat)
    (TA TB : Tree (CSym m n))
    (hsh : TA.shape = TB.shape) (hhsA : TA.shape.hs = m * n) (bs : List Bool) :
    (encodeTree m n TA TB bs).shape.hs ≤ m * n + 1 := by
  induction bs with
  | nil =>
    show 1 ≤ m * n + 1
    omega
  | cons b bs ih =>
    simp only [encodeTree, Tree.shape, Shape.hs]
    have hbr : (if b then TB else TA).shape.hs = m * n := by
      cases b <;> simp [← hsh, hhsA]
    rw [hbr]
    exact (hsStep_le_iff _ _ (m * n + 1)).mpr ⟨by omega, ih, by omega, Or.inr (by omega)⟩

theorem encodeTree_evalU (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (TA TB : Tree (CSym m n))
    (hA : evalU m n TA = .A ⟨m - 1, by omega⟩)
    (hB : evalU m n TB = .B ⟨n - 1, by omega⟩) (bs : List Bool) :
    evalU m n (encodeTree m n TA TB bs) = .W := by
  induction bs with
  | nil => simp [encodeTree, witnessW, evalU, stepU]
  | cons b bs ih =>
    simp only [encodeTree, evalU, ih]
    cases b <;> simp [hA, hB, stepU, isTargetA, isTargetB] <;> omega

private theorem encodeTree_evalM_eq (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (TA TB : Tree (CSym m n))
    (hA : evalU m n TA = .A ⟨m - 1, by omega⟩)
    (hB : evalU m n TB = .B ⟨n - 1, by omega⟩)
    (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    evalM m n (encodeTree m n TA TB bs) (spinePath k) =
      if getBit bs k = some true then .Y else .D := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [encodeTree, spinePath, evalM,
        encodeTree_evalU m n hm hn TA TB hA hB bs, getBit]
      cases b <;> simp [hA, hB, stepM, isTargetB] <;> omega
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < bs.length := by omega
      simp only [encodeTree, spinePath, evalM, ih k' hk', getBit]
      by_cases hg : getBit bs k' = some true <;> cases b <;>
        simp [hg, hA, hB, stepU, isTargetA, isTargetB] <;> omega

theorem encodeTree_readout (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (TA TB : Tree (CSym m n))
    (hA : evalU m n TA = .A ⟨m - 1, by omega⟩)
    (hB : evalU m n TB = .B ⟨n - 1, by omega⟩)
    (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    outState (evalM m n (encodeTree m n TA TB bs) (spinePath k)) = true ↔
      getBit bs k = some true := by
  rw [encodeTree_evalM_eq m n hm hn TA TB hA hB bs k hk]
  by_cases hg : getBit bs k = some true <;> simp [hg, outState]

theorem encodeTree_ansTable_injective (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (TA TB : Tree (CSym m n))
    (hA : evalU m n TA = .A ⟨m - 1, by omega⟩)
    (hB : evalU m n TB = .B ⟨n - 1, by omega⟩)
    {bs₁ bs₂ : List Bool} (hlen : bs₁.length = bs₂.length)
    (heq : ansTable m n (encodeTree m n TA TB bs₁) =
           ansTable m n (encodeTree m n TA TB bs₂)) :
    bs₁ = bs₂ := by
  apply getBit_ext hlen
  intro k hk
  obtain ⟨b1, hb1⟩ := getBit_some_of_lt bs₁ k hk
  obtain ⟨b2, hb2⟩ := getBit_some_of_lt bs₂ k (hlen ▸ hk)
  have h1 := encodeTree_readout m n hm hn TA TB hA hB bs₁ k hk
  have h2 := encodeTree_readout m n hm hn TA TB hA hB bs₂ k (hlen ▸ hk)
  have hk_eq := congrFun heq (some (spinePath k))
  simp only [ansTable] at hk_eq
  rw [hb1, hb2]
  cases b1 <;> cases b2
  · rfl
  · have hr2 := h2.mpr (by simp [hb2])
    rw [← hk_eq] at hr2
    have := h1.mp hr2; simp [hb1] at this
  · have hr1 := h1.mpr (by simp [hb1])
    rw [hk_eq] at hr1
    have := h2.mp hr1; simp [hb2] at this
  · rfl

theorem high_hs_index_family (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ enc : List Bool → Tree (CSym m n),
      (∀ bs, (enc bs).shape.size = 3 + bs.length * 2 ^ (m * n + 1)) ∧
      (∀ bs, (enc bs).shape.hs ≤ m * n + 1) ∧
      (∀ bs₁ bs₂, bs₁.length = bs₂.length → (enc bs₁).shape = (enc bs₂).shape) ∧
      (∀ bs k, k < bs.length →
        (outState (evalM m n (enc bs) (spinePath k)) = true ↔
          getBit bs k = some true)) ∧
      (∀ bs₁ bs₂, bs₁.length = bs₂.length →
        ansTable m n (enc bs₁) = ansTable m n (enc bs₂) → bs₁ = bs₂) := by
  obtain ⟨hsh, hhs, hsz, hA, hB⟩ := perfect_achieves_target m n hm hn
  let TA := perfectTreeA m n (by omega) (m * n)
  let TB := perfectTreeB m n (by omega) (m * n)
  refine ⟨encodeTree m n TA TB, ?_, ?_, ?_, ?_, ?_⟩
  · exact encodeTree_size m n TA TB hsh hsz
  · exact encodeTree_hs_le m n TA TB hsh hhs
  · exact fun _ _ hlen => encodeTree_sameShape m n TA TB hsh hlen
  · exact fun bs k hk => encodeTree_readout m n hm hn TA TB hA hB bs k hk
  · exact fun _ _ hlen heq => encodeTree_ansTable_injective m n hm hn TA TB hA hB hlen heq

#print axioms all_states_reachable_le_5
#print axioms common_shape_path_congruence
#print axioms target_pair_path_ge_mn
#print axioms min_depth_bounds
#print axioms target_pair_min_hs_and_size
#print axioms perfect_achieves_target
#print axioms evalM_Y_or_D
#print axioms evalM_right_eq_D
#print axioms evalM_eq_Y_imp_evalU_W
#print axioms evalU_eq_Y_imp_evalM_D
#print axioms hs_le_mn_at_most_one_ambig
#print axioms ansTable_tetrachotomy
#print axioms low_hs_distinct_tables_le_4
#print axioms encodeTree_size
#print axioms encodeTree_hs_le
#print axioms encodeTree_readout
#print axioms encodeTree_ansTable_injective
#print axioms high_hs_index_family
end CoprimePeriod
