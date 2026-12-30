import FirstBatch.IV.Annealed
import FirstBatch.IV.RasterExact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Exact solution of the discrete mean-count recurrence and its scaling limit -/

open Finset Filter Topology
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable {M : ℕ} {x t : ℝ}

def increment (M : ℕ) := Real.sqrt (occupiedProb (1/(M:ℝ)^2):ℝ)

lemma increment_sq (M : ℕ) :
    increment M ^ 2 = (occupiedProb (1/(M:ℝ)^2):ℝ) :=
  Real.sq_sqrt (occupiedProb _).property.1

lemma increment_nonneg (M : ℕ) : 0 ≤ increment M := Real.sqrt_nonneg _

lemma increment_le (M : ℕ) : increment M ≤ 1/(M:ℝ) := by
  have h : increment M ^ 2 ≤ (1/(M:ℝ))^2 := by
    rw [increment_sq,div_pow,one_pow]
    exact occupiedProb_le (by positivity)
  nlinarith [increment_nonneg M,show 0 ≤ 1/(M:ℝ) by positivity]

lemma increment_ge (hM : 0 < M) : 1/((M:ℝ)+1) ≤ increment M := by
  have hx : 0 < 1 / (M:ℝ)^2 := by positivity
  have h : Real.exp (-(1/(M:ℝ)^2)) ≤ 1/(1/(M:ℝ)^2+1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
  have he : 1/((M:ℝ)^2+1) = 1 - 1/(1/(M:ℝ)^2+1) := by
    field_simp
    ring
  have ht : (1/((M:ℝ)+1))^2 ≤ increment M ^ 2 := by
    rw [div_pow,one_pow,increment_sq,occupiedProb_eq hx.le]
    exact (one_div_le_one_div_of_le (by positivity : 0 < (M:ℝ)^2+1)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) M] : (M:ℝ)^2 + 1 ≤ (M+1:ℝ)^2)).trans
      (he.trans_le (sub_le_sub_left h _))
  nlinarith [increment_nonneg M,show 0 ≤ 1/((M:ℝ)+1) by positivity]

lemma eigen (M : ℕ) (hx : x^2 = (occupiedProb (1/(M:ℝ)^2):ℝ)) (n : ℕ) :
    annealed M n + x * ∑ i ∈ range n, annealed M i = (1+x)^n := by
  induction n with
  | zero => simp [annealed_zero]
  | succ n ih =>
    rw [annealed_recurrence,sum_range_succ,pow_succ (1+x) n,← ih,← hx]
    ring

lemma annealed_formula (M n : ℕ) :
    annealed M n = ((1+increment M)^n + (1+ -increment M)^n)/2 := by
  have h₁ := eigen M (increment_sq M) n
  have h₂ := eigen M (x := -increment M) ((neg_sq _).trans (increment_sq M)) n
  linarith

lemma increment_zero : Tendsto increment atTop (𝓝 0) := by
  have hu : Tendsto (fun M : ℕ => 1/(M:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    increment_nonneg increment_le

lemma increment_scaled : Tendsto (fun M : ℕ => (M:ℝ)*increment M) atTop (𝓝 1) := by
  have hs : Tendsto (fun M : ℕ => (M:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun M : ℕ => 1 - 1/((M:ℝ)+1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with M hM
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (increment_ge hM) (Nat.cast_nonneg _))
    exact le_of_eq (by field_simp)
  · filter_upwards [eventually_gt_atTop 0] with M hM
    refine (mul_le_mul_of_nonneg_left (increment_le M) (Nat.cast_nonneg _)).trans_eq ?_
    field_simp

lemma cell_scale (ht : 0 ≤ t) :
    Tendsto (fun M : ℕ => (Poisson.atCell M t:ℝ) / M) atTop (𝓝 t) := by
  have hl : Tendsto (fun M : ℕ => t - 1/(M:ℝ)) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with M hM
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),Poisson.atCell]
    linarith [Nat.lt_floor_add_one ((M:ℝ)*t)]
  · filter_upwards [eventually_gt_atTop 0] with M hM
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact Nat.floor_le (by positivity)

lemma increment_cells (ht : 0 ≤ t) :
    Tendsto (fun M : ℕ => (Poisson.atCell M t:ℝ) * increment M) atTop (𝓝 t) := by
  have h := (cell_scale ht).mul increment_scaled
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  field_simp
  ring

end
end FirstBatch.IV.Grid
