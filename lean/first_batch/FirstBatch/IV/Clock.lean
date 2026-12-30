import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The square-root clock and summable mean discrepancies

An exact telescoping argument controls short-slot rates and mean matching.
It avoids an asymptotic expansion near the left boundary of the triangle.
-/

open Finset Filter Topology

namespace FirstBatch.IV
noncomputable section

def clock (b i : ℕ) : ℝ := 2 * Real.sqrt b * Real.sqrt i
def width (b i : ℕ) := clock b (i+1) - clock b i
def cellSum (b i : ℕ) := clock b (i+1) + clock b i
def admissible (b i : ℕ) (R : ℝ) := (range i).filter fun j => clock b i - clock b j ≤ R
def shortRate (b i : ℕ) (R : ℝ) := ((admissible b i R).card : ℝ) / (i : ℝ)
def matchCost (b i : ℕ) (R : ℝ) :=
  ∑ j ∈ admissible b i R, (width b j * width b i - (b:ℝ)/i)

variable {b i j : ℕ} {R : ℝ}

@[simp] lemma clock_zero (b : ℕ) : clock b 0 = 0 := by simp [clock]

lemma clock_sq (b i : ℕ) : (clock b i)^2 = 4 * (b:ℝ) * i := by
  unfold clock
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg b), Real.sq_sqrt (Nat.cast_nonneg i)]
  norm_num

lemma clock_nonneg (b i : ℕ) : 0 ≤ clock b i := by unfold clock; positivity

lemma clock_mono (b : ℕ) : Monotone (clock b) := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast h)) (by positivity)

lemma clock_strict (hb : 0 < b) : StrictMono (clock b) := by
  intro i j h
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast h)) (by positivity)

lemma clock_pos (hb : 0 < b) (hi : 0 < i) : 0 < clock b i := by
  unfold clock
  positivity

lemma width_nonneg (b i : ℕ) : 0 ≤ width b i := sub_nonneg.mpr (clock_mono b (Nat.le_succ i))

lemma width_pos (hb : 0 < b) (i : ℕ) : 0 < width b i :=
  sub_pos.mpr (clock_strict hb (Nat.lt_succ_self i))

lemma cellSum_pos (hb : 0 < b) (i : ℕ) : 0 < cellSum b i :=
  add_pos_of_pos_of_nonneg (clock_pos hb (Nat.succ_pos i)) (clock_nonneg _ _)

lemma width_product (b i : ℕ) : width b i * cellSum b i = 4 * (b:ℝ) := by
  unfold width cellSum
  rw [mul_comm, ← sq_sub_sq, clock_sq, clock_sq, Nat.cast_add, Nat.cast_one]
  ring

lemma width_formula (hb : 0 < b) (i : ℕ) :
    width b i = 4 * (b:ℝ) / cellSum b i :=
  (eq_div_iff (cellSum_pos hb i).ne').mpr (width_product b i)

lemma width_antitone (hb : 0 < b) : Antitone (width b) := by
  intro i j h
  rw [width_formula hb, width_formula hb]
  exact div_le_div_of_nonneg_left (by positivity) (cellSum_pos hb _)
    (add_le_add (clock_mono b (Nat.succ_le_succ h)) (clock_mono b h))

lemma width_mul_clock_le (b i : ℕ) : width b i * clock b i ≤ 2*(b:ℝ) := by
  have h := width_product b i
  unfold cellSum at h
  have hw := sq_nonneg (width b i)
  unfold width at *
  nlinarith

lemma width_sq_le (hb : 0 < b) (hi : 0 < i) :
    width b i ^ 2 ≤ (b:ℝ) / i := by
  have h := pow_le_pow_left₀ (mul_nonneg (width_nonneg b i) (clock_nonneg b i))
    (width_mul_clock_le b i) 2
  rw [mul_pow, clock_sq] at h
  apply (le_div_iff₀ (by positivity : (0:ℝ) < i)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 4*(b:ℝ) by positivity)
  nlinarith

/-- The concavity inequality in (5.21), with no predecessor subtraction at i=1. -/
lemma cellSum_product_lt (hb : 0 < b) (hji : j < i) :
    cellSum b j * cellSum b i < 16 * (b:ℝ) * i := by
  have h₁ := clock_mono b (show j+1 ≤ i from hji)
  have h₂ := clock_strict hb (hji.trans (Nat.lt_succ_self i))
  have h₃ : (clock b j)^2 + (clock b (i+1))^2 ≤ 2 * (clock b i)^2 := by
    rw [clock_sq, clock_sq, clock_sq, Nat.cast_add, Nat.cast_one]
    have hji' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast hji
    nlinarith [mul_le_mul_of_nonneg_left hji' (Nat.cast_nonneg (α := ℝ) b)]
  have h₄ : clock b j + clock b (i+1) < 2 * clock b i := by
    have hs := sq_pos_of_pos (sub_pos.mpr h₂)
    nlinarith [clock_nonneg b j, clock_nonneg b (i+1), clock_nonneg b i]
  have h₅ : cellSum b j + cellSum b i < 4 * clock b i := by
    unfold cellSum
    linarith
  have h₆ := pow_lt_pow_left₀ h₅ (add_pos (cellSum_pos hb j) (cellSum_pos hb i)).le
    (by decide : (2:ℕ) ≠ 0)
  nlinarith [sq_nonneg (cellSum b j - cellSum b i), clock_sq b i]

/-- Lemma 5.4. The correction always adds intensity. -/
theorem match_direction (hb : 0 < b) (hji : j < i) :
    (b:ℝ) / i < width b j * width b i := by
  have hi := Nat.zero_lt_of_lt hji
  rw [width_formula hb, width_formula hb, div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) (mul_pos (cellSum_pos hb _) (cellSum_pos hb _))]
  nlinarith [mul_lt_mul_of_pos_left (cellSum_product_lt hb hji)
    (show 0 < (b:ℝ) by positivity)]

lemma matchCost_nonneg (hb : 0 < b) (i : ℕ) (R : ℝ) : 0 ≤ matchCost b i R :=
  sum_nonneg fun _ hj => sub_nonneg.mpr
    (match_direction hb (mem_range.mp (mem_filter.mp hj).1)).le

lemma shortRate_nonneg (b i : ℕ) (R : ℝ) : 0 ≤ shortRate b i R := by
  unfold shortRate
  positivity

lemma shortRate_le_one (b i : ℕ) (R : ℝ) : shortRate b i R ≤ 1 := by
  by_cases hi : i = 0
  · simp [shortRate,hi]
  apply (div_le_iff₀ (show 0 < (i:ℝ) by positivity)).mpr
  rw [one_mul]
  exact_mod_cast (card_le_card (filter_subset _ (range i))).trans_eq (card_range i)

lemma admissible_interval (b i : ℕ) (hR : 0 ≤ R) :
    ∃ k ≤ i, clock b i - clock b k ≤ R ∧ admissible b i R = Ico k i := by
  have h : ∃ k, clock b i - clock b k ≤ R := ⟨i, by simpa using hR⟩
  let k := Nat.find h
  have hk : clock b i - clock b k ≤ R := Nat.find_spec h
  refine ⟨k, Nat.find_min' h (by simpa using hR), hk, ?_⟩
  ext j
  simp only [admissible, mem_filter, mem_range, mem_Ico]
  exact ⟨fun hj => ⟨Nat.find_min' h hj.2, hj.1⟩,
    fun hj => ⟨hj.2, (sub_le_sub_left (clock_mono b hj.1) _).trans hk⟩⟩

lemma sum_width (b : ℕ) {k i : ℕ} (h : k ≤ i) :
    ∑ j ∈ Ico k i, width b j = clock b i - clock b k := by
  rw [sum_Ico_eq_sub _ h]
  simp only [width, sum_range_sub, clock_zero, sub_zero]

/-- Rowwise estimate for (5.16), uniform in the cutoff. -/
lemma shortRate_sq (hb : 0 < b) (hi : 0 < i) (hR : 0 ≤ R) :
    (shortRate b i R)^2 ≤ R^2 / ((b:ℝ) * i) := by
  obtain ⟨k,hk,hd,hA⟩ := admissible_interval b i hR
  have hk' : (k:ℝ) ≤ (i:ℝ) := by exact_mod_cast hk
  have h₁ : 2 * (b:ℝ) * ((i:ℝ) - k) ≤ R * clock b i := by
    have h₂ := mul_le_mul_of_nonneg_right hd (clock_nonneg b i)
    nlinarith [clock_sq b i, clock_sq b k, sq_nonneg (clock b i - clock b k)]
  have h₃ := pow_le_pow_left₀
    (mul_nonneg (by positivity) (sub_nonneg.mpr hk')) h₁ 2
  rw [mul_pow R, clock_sq] at h₃
  rw [shortRate, hA, Nat.card_Ico, Nat.cast_sub hk, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (b:ℝ) by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) i)]

/-- A sharper form of (5.24). The rowwise correction is at most R²/(4i).
The identity `∑ Δⱼ = tᵢ - tₖ` also covers rows that include cell zero. -/
theorem matchCost_le (b : ℕ) (hi : 0 < i) (hR : 0 ≤ R) :
    matchCost b i R ≤ R^2 / (4*(i:ℝ)) := by
  obtain ⟨k,hk,hd,hA⟩ := admissible_interval b i hR
  have h₀ := sub_nonneg.mpr (clock_mono b hk)
  have he : 4 * (i:ℝ) * width b i ≤ 2 * clock b i := by
    by_cases hb : b = 0
    · simp [hb, width, clock]
    apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (width_mul_clock_le b i) (clock_nonneg b i),
      congrArg (fun x => width b i * x) (clock_sq b i)]
  have hx := mul_le_mul_of_nonneg_left he h₀
  have hs := pow_le_pow_left₀ h₀ hd 2
  rw [matchCost, hA, sum_sub_distrib, ← sum_mul, sum_width b hk, sum_const,
    Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*i)).mpr
  have hi' : (0:ℝ) < i := by positivity
  rw [sub_mul, mul_assoc ((i:ℝ) - k), show (b:ℝ) / i * (4*i) = 4*b by field_simp; ring]
  nlinarith [clock_sq b i, clock_sq b k]

/-- Elementary harmonic bound, with the zero index explicitly skipped. -/
lemma sum_recip_le (n : ℕ) :
    (∑ i ∈ Icc 1 n, 1/(i:ℝ)) ≤ 1 + Real.log (n+1) := by
  have h (k : ℕ) : (∑ i ∈ Icc 1 (k+1), 1/(i:ℝ)) ≤ 1 + Real.log (k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : Icc 1 (k+1+1) = insert (k+1+1) (Icc 1 (k+1)) := by
        ext i
        simp only [mem_Icc, mem_insert]
        omega
      rw [he, sum_insert (by simp)]
      push_cast
      have hl := Real.log_le_sub_one_of_pos
        (show 0 < ((k:ℝ)+1) / (k+1+1) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at hl
      have he' : ((k:ℝ)+1)/(k+1+1) + 1/(k+1+1) = 1 := by
        rw [← add_div, div_self (by positivity)]
      linarith
  have hs : Icc 1 n ⊆ Icc 1 (n+1) := Icc_subset_Icc le_rfl (Nat.le_succ _)
  exact le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) (h n)

theorem match_total_le (b n : ℕ) (hR : 0 ≤ R) :
    (∑ i ∈ Icc 1 n, matchCost b i R) ≤ R^2 / 4 * (1 + Real.log (n+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_recip_le n)
    (by positivity : 0 ≤ R^2/4))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact (matchCost_le b (mem_Icc.mp hi).1 hR).trans_eq (by ring)

theorem shortRate_total_le (hb : 0 < b) (n : ℕ) (hR : 0 ≤ R) :
    (∑ i ∈ Icc 1 n, (shortRate b i R)^2) ≤ R^2 / b * (1 + Real.log (n+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_recip_le n)
    (by positivity : 0 ≤ R^2/b))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact (shortRate_sq hb (mem_Icc.mp hi).1 hR).trans_eq (by ring)

/-- Diagonal cost (5.7), including the non-negligible first cell. -/
theorem diagonal_total_le (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ range (n+1), width b i ^ 2 / 2) ≤
      2*(b:ℝ) + b/2 * (1 + Real.log (n+1)) := by
  have he : range (n+1) = insert 0 (Icc 1 n) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have h₀ : width b 0 ^ 2 / 2 = 2*(b:ℝ) := by
    rw [width, clock_zero, sub_zero, clock_sq]
    norm_num
    ring
  rw [he, sum_insert (by simp), h₀]
  apply add_le_add_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_recip_le n)
    (by positivity : (0:ℝ) ≤ b/2))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact (div_le_div_of_nonneg_right (width_sq_le hb (mem_Icc.mp hi).1)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end FirstBatch.IV
