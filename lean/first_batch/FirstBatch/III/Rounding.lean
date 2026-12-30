import FirstBatch.III.Finite
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

/-! # Shared-offset rounding

A finite layer-cake proof avoids treating each rounded number as an
independent random variable. Only *one* threshold is ever used at a time.
The coefficients may be signed. -/

noncomputable section
open Finset
namespace FirstBatch.III

private theorem thresholds {X : Type} (x a : X → ℝ) (B : ℝ)
    (s : Finset X) (l : ℝ) (hl : l ≤ 1)
    (hx : ∀ i ∈ s, l ≤ x i ∧ x i ≤ 1)
    (h : ∀ t : ℝ, l ≤ t → t < 1 → (∑ i ∈ s, if t < x i then a i else 0) ≤ B) :
    (∑ i ∈ s, a i * (x i - l)) ≤ (1 - l) * B := by
  classical
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rcases hl.eq_or_lt with rfl | hlt
      · simp
      · simpa using mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ B by simpa using h l le_rfl hlt)
    obtain ⟨j, hj, hm⟩ := exists_min_image s x hs
    have hstep : (∑ i ∈ s.erase j, a i * (x i - x j)) ≤ (1 - x j) * B := by
      refine ih (s.erase j) (erase_ssubset hj) (x j) (hx j hj).2 ?_ ?_
      · intro i hi
        exact ⟨hm i (mem_of_mem_erase hi), (hx i (mem_of_mem_erase hi)).2⟩
      · intro t hjt ht
        have ht' := h t ((hx j hj).1.trans hjt) ht
        rw [← sum_erase_add _ _ hj, if_neg (not_lt_of_ge hjt), add_zero] at ht'
        exact ht'
    have hlo : (∑ i ∈ s, a i) * (x j - l) ≤ B * (x j - l) := by
      rcases (hx j hj).1.eq_or_lt with h0 | h0
      · simp [h0]
      · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h0.le)
        refine le_trans ?_ (h l le_rfl (h0.trans_le (hx j hj).2))
        exact sum_le_sum fun i hi => by rw [if_pos (h0.trans_le (hm i hi))]
    have he : (∑ i ∈ s, a i * (x i - x j)) = ∑ i ∈ s.erase j, a i * (x i - x j) := by
      rw [← sum_erase_add _ _ hj]
      simp
    calc
      _ = (∑ i ∈ s, a i * (x i - x j)) + (∑ i ∈ s, a i) * (x j - l) := by
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ (1 - x j) * B + B * (x j - l) := add_le_add (he.trans_le hstep) hlo
      _ = _ := by ring

/-- Round upward when the fractional part exceeds the common threshold. -/
def rounded (t z : ℝ) : ℤ := ⌊z⌋ + if t < Int.fract z then 1 else 0

theorem rounded_mono (t : ℝ) : Monotone (rounded t) := by
  intro x y h
  have hf := Int.floor_mono h
  rcases hf.eq_or_lt with he | hlt
  · have hfr : Int.fract x ≤ Int.fract y := by
      rw [Int.fract, Int.fract, he]
      linarith
    unfold rounded
    split_ifs <;> first | omega | linarith
  · unfold rounded
    split_ifs <;> omega

theorem rounded_one (t x : ℝ) : rounded t (x+1) = rounded t x + 1 := by
  have h : Int.fract (x+1) = Int.fract x := by
    rw [Int.fract, Int.fract, Int.floor_add_one]
    push_cast
    ring
  rw [rounded, rounded, h, Int.floor_add_one]
  omega

@[simp] theorem rounded_zero {t : ℝ} (ht : 0 ≤ t) : rounded t 0 = 0 := by
  simp [rounded, ht]

/-- Average a pathwise bound over all common shifts, using a finite partition. -/
theorem average_rounded {X : Type} [Fintype X] (z a : X → ℝ) (B : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t < 1 → (∑ i, a i * rounded t (z i)) ≤ B) :
    (∑ i, a i * z i) ≤ B := by
  let base := ∑ i, a i * (⌊z i⌋ : ℝ)
  have h' := thresholds (fun i => Int.fract (z i)) a (B - base) univ 0
    zero_le_one (fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) (by
      intro t ht ht'
      rw [le_sub_iff_add_le, add_comm]
      unfold base
      rw [← sum_add_distrib]
      simpa [rounded, mul_add, mul_ite] using h t ht ht')
  simp only [sub_zero, one_mul] at h'
  rw [le_sub_iff_add_le, add_comm] at h'
  unfold base at h'
  simpa only [← sum_add_distrib, ← mul_add, Int.floor_add_fract] using h'

/-- A two-alphabet form for differences of sums or expectations. -/
theorem average_difference {X Y : Type} [Fintype X] [Fintype Y]
    (x a : X → ℝ) (y b : Y → ℝ) (B : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (∑ i, a i * rounded t (x i)) - (∑ j, b j * rounded t (y j)) ≤ B) :
    (∑ i, a i * x i) - (∑ j, b j * y j) ≤ B := by
  have h' := average_rounded (Sum.elim x y) (Sum.elim a (fun j => -b j)) B (by
    intro t ht ht'
    simpa [Fintype.sum_sum_type, sum_neg_distrib, sub_eq_add_neg] using h t ht ht')
  simpa [Fintype.sum_sum_type, sum_neg_distrib, sub_eq_add_neg] using h'

end FirstBatch.III
