import FirstBatch.III.Bits
import Mathlib.Algebra.Module.BigOperators

/-! # Paths, response functions and the difference transform (sections 2 and 3.1)

Coordinates of a word of length `d` have zero-based indices. Difference
coordinates run from `0` through `d`, exactly as in the article. -/

open Finset
namespace FirstBatch.III
variable {d : ℕ}

/-- Input to the stage producing coordinate `i`. -/
def prev (z : Bit) (x : Word d) (i : Fin d) : Bit := prepend z x i.castSucc

/-- The set of stages where a unit needs an extra read. -/
def conflicts (x y : Word d) : Finset (Fin d) :=
  univ.filter fun i => prev 0 x i = prev 1 y i ∧ x i ≠ y i

def r (x y : Word d) : ℕ := (conflicts x y).card

/-- The last argument of each response function is the assignment on the permitted
stages. It is fixed at zero on every other stage. -/
def Realizes (x y : Word d) (S : Finset (Fin d)) : Prop :=
  ∃ f : Fin d → Bit → Bit → Bit, ∀ i,
    f i (prev 0 x i) 0 = x i ∧ f i (prev 1 y i) (if i ∈ S then 1 else 0) = y i

theorem realizes_iff (x y : Word d) (S : Finset (Fin d)) :
    Realizes x y S ↔ conflicts x y ⊆ S := by
  constructor
  · rintro ⟨f, hf⟩ i hi
    obtain ⟨_, hxy, hne⟩ := mem_filter.mp hi
    by_contra hn
    obtain ⟨h₀, h₁⟩ := hf i
    rw [if_neg hn, ← hxy, h₀] at h₁
    exact hne h₁
  · intro h
    refine ⟨fun i a b => if a = prev 0 x i ∧ b = 0 then x i else y i, fun i => ?_⟩
    refine ⟨by simp, ?_⟩
    by_cases hi : i ∈ S
    · simp [hi]
    by_cases hh : prev 1 y i = prev 0 x i
    · have he : x i = y i := by
        by_contra hn
        exact hi (h (mem_filter.mpr ⟨mem_univ i, hh.symm, hn⟩))
      simp [hi, he]
    · simp [hi, hh]

theorem min_reads (x y : Word d) :
    IsLeast {n | ∃ S, Realizes x y S ∧ S.card = n} (r x y) := by
  refine ⟨⟨conflicts x y, (realizes_iff ..).mpr (Subset.refl _), rfl⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact card_le_card ((realizes_iff ..).mp hS)

theorem pure_realization (x y : Word d) : Realizes x y ∅ ↔ r x y = 0 := by
  simp [realizes_iff, r]

/-- Assignment-dependent difference transform with a zero after the last state. -/
def D (z : Bit) (x : Word d) : Word (d+1) := prepend z x + append x 0

@[simp] theorem parity_D (z : Bit) (x : Word d) : parity (D z x) = z := by
  simp [D, parity_add]

theorem D_add (a b : Bit) (x y : Word d) : D a x + D b y = D (a+b) (x+y) := by
  rw [D, D, D, add_add_add_comm, prepend_add, append_add, zero_add]

@[simp] theorem D_zero : D 0 (0 : Word d) = 0 := by
  simpa only [word_double, zero_add] using (D_add 0 0 (0 : Word d) 0).symm

def difference (d : ℕ) : Word d →ₗ[Bit] Word (d+1) where
  toFun := D 0
  map_add' x y := by simpa using (D_add 0 0 x y).symm
  map_smul' a x := by rcases bit_cases a with rfl | rfl <;> simp

theorem D_assignment (z : Bit) (x : Word d) :
    D z x = difference d x + z • unit 0 := by
  change prepend z x + append x 0 = prepend 0 x + append x 0 + z • unit 0
  rw [add_right_comm]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [unit]

/-- The prefix containing `i` ones. -/
def pref (i : Fin (d+1)) : Word d := fun j => if j.val < i.val then 1 else 0

@[simp] theorem pref_zero : pref (0 : Fin (d+1)) = 0 := by
  funext i
  simp [pref]

@[simp] theorem pref_last : pref (Fin.last d) = (fun _ => 1) := by
  funext i
  simp [pref, i.isLt]

theorem difference_pref (i : Fin (d+1)) :
    difference d (pref i) = unit 0 + unit i := by
  have hp (j : Fin (d+1)) :
      prepend 0 (pref i) j = if 0 < j.val ∧ j.val ≤ i.val then 1 else 0 := by
    cases j using Fin.cases with
    | zero => simp
    | succ k => simp [pref, Nat.succ_le_iff]
  have ha (j : Fin (d+1)) :
      append (pref i) 0 j = if j.val < i.val then 1 else 0 := by
    cases j using Fin.lastCases with
    | last => simp [show ¬ d < i.val by omega]
    | cast k => simp [pref]
  change prepend 0 (pref i) + append (pref i) 0 = _
  funext j
  simp only [Pi.add_apply, hp, ha, unit, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | omega | simp

/-- Inversion by summing the differences from the right. -/
def assemble (b : Word (d+1)) : Word d := ∑ i, b i • pref i

theorem D_assemble (b : Word (d+1)) : D (parity b) (assemble b) = b := by
  rw [D_assignment, assemble, map_sum]
  simp only [map_smul, difference_pref, smul_add, sum_add_distrib, ← sum_smul,
    sum_units, parity]
  rw [add_right_comm, word_double, zero_add]

theorem D_injective (z : Bit) : Function.Injective (@D d z) := by
  let f := fun x : Word d => rest (D z x)
  have hs : Function.Surjective f := by
    intro t
    refine ⟨assemble (extend z t), ?_⟩
    have h := D_assemble (extend z t)
    rw [parity_extend] at h
    exact (congrArg rest h).trans (rest_extend ..)
  intro x y h
  exact (Finite.injective_iff_surjective.mpr hs) (congrArg rest h)

@[simp] theorem assemble_D (z : Bit) (x : Word d) : assemble (D z x) = x := by
  apply D_injective z
  simpa using D_assemble (D z x)

/-- The image really is the entire parity class. -/
def diffEquiv (z : Bit) (d : ℕ) : Word d ≃ {b : Word (d+1) // parity b = z} where
  toFun x := ⟨D z x, parity_D z x⟩
  invFun b := assemble b.val
  left_inv := assemble_D z
  right_inv b := Subtype.ext (by simpa only [b.2] using D_assemble b.val)

private def bitVal (a : Bit) : ℕ := if a = 0 then 0 else 1

private theorem count_change : ∀ a b s t : Bit,
    (if a + s = b + t then 0 else 1) + bitVal (s+t) =
      bitVal (a+b) + 2 * (if a = b ∧ s ≠ t then 1 else 0) := by decide

theorem separation_sum (x y : Word d) :
    r x y = ∑ i : Fin d, if prev 0 x i = prev 1 y i ∧ x i ≠ y i then 1 else 0 := by
  rw [r, conflicts, card_filter]

/-- Equation (4). There is one more fall than rise along the augmented word. -/
theorem distance_D (x y : Word d) : hammingDist (D 0 x) (D 1 y) = 1 + 2 * r x y := by
  let p := prepend 0 x
  let q := prepend 1 y
  let s := append x 0
  let t := append y 0
  have h := sum_congr (s₁ := univ) rfl (fun j _ => count_change (p j) (q j) (s j) (t j))
  simp only [sum_add_distrib, ← mul_sum] at h
  have hs : (∑ j, bitVal (s j + t j)) = ∑ i, bitVal (x i + y i) := by
    rw [Fin.sum_univ_castSucc]
    simp [s, t, bitVal]
  have hp : (∑ j, bitVal (p j + q j)) = 1 + ∑ i, bitVal (x i + y i) := by
    rw [Fin.sum_univ_succ]
    simp [p, q, bitVal]
  have hr : (∑ j, if p j = q j ∧ s j ≠ t j then 1 else 0) = r x y := by
    rw [Fin.sum_univ_castSucc, separation_sum]
    simp [s, t, prev, p, q]
  rw [hs, hp, hr] at h
  rw [dist_sum]
  change (∑ j, if p j + s j = q j + t j then 0 else 1) = _
  omega

@[simp] theorem pure_iff_dist (x y : Word d) :
    hammingDist (D 0 x) (D 1 y) = 1 ↔ r x y = 0 := by
  rw [distance_D]
  omega

theorem D_pref (x : Word d) (i : Fin (d+1)) :
    D 1 (x + pref i) = flip (D 0 x) i := by
  rw [D_assignment, map_add, difference_pref, one_smul, add_assoc, add_right_comm (unit 0),
    word_double, zero_add]
  rfl

theorem pure_iff_pref (x y : Word d) : r x y = 0 ↔ ∃ i : Fin (d+1), y = x + pref i := by
  rw [← pure_iff_dist, dist_one_iff]
  exact exists_congr fun i => by rw [← D_pref, (D_injective 1).eq_iff]

@[simp] theorem r_self (x : Word d) : r x x = 0 := by
  exact (pure_iff_pref ..).mpr ⟨0, by simp⟩

theorem D_flip (x : Word d) (z : Bit) (i : Fin d) :
    D z (flip x i) = flip (flip (D z x) i.succ) i.castSucc := by
  rw [D, D, ← flip_prepend, ← flip_append]
  simp only [flip, add_assoc, add_left_comm, add_comm]

theorem r_flip (x y : Word d) (i : Fin d) :
    r x (flip y i) ≤ r x y + 1 := by
  have h := dist_flip_le (D 0 x) (D 1 y) i.succ
  have h' := dist_flip_le (D 0 x) (flip (D 1 y) i.succ) i.castSucc
  rw [← D_flip, distance_D] at h'
  rw [distance_D] at h
  omega

theorem r_le (x y : Word d) : r x y ≤ d / 2 := by
  have h := hammingDist_le_card_fintype (x := D 0 x) (y := D 1 y)
  rw [distance_D, Fintype.card_fin] at h
  omega

end FirstBatch.III
