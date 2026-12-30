import FirstBatch.IV.Scale
import FirstBatch.IV.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Polylogarithmic growth is negligible on the fourth-root scale -/

open Filter Topology

namespace FirstBatch.IV.ClockGrid
noncomputable section

lemma fourthRoot_rpow {x : ℝ} (hx : 0 ≤ x) : fourthRoot x = x ^ (1/4:ℝ) := by
  rw [fourthRoot,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx]
  norm_num

lemma log_pow_small (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log n)^k / fourthRoot n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ)<1/4 by norm_num)).tendsto_div_nhds_zero
  apply (h.comp tendsto_natCast_atTop_atTop).congr'
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply,Real.rpow_natCast,fourthRoot_rpow (Nat.cast_nonneg _)]

lemma ell_small (k : ℕ) :
    Tendsto (fun n : ℕ => (ell n)^k / fourthRoot n) atTop (𝓝 0) := by
  have ht := (log_pow_small k).const_mul ((3:ℝ)^k)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n =>
      div_nonneg (pow_nonneg (ell_pos n).le _) (Real.sqrt_nonneg _)
  · have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2,h.eventually (eventually_ge_atTop 1)] with n hn hl
    rw [← mul_div_assoc,← mul_pow]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply pow_le_pow_left₀ (ell_pos n).le
    have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h₃ := Real.log_le_log (by positivity : 0 < (n:ℝ)+2)
      (show (n:ℝ)+2 ≤ (n:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at h₃
    unfold ell
    push_cast at h₃
    linarith

lemma Bound.small {f : ℕ → ℝ} {k : ℕ} (h : Bound logScale k f) :
    Tendsto (fun n : ℕ => f n / fourthRoot n) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := h
  have ht := (ell_small k).const_mul C
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => div_nonneg (h n).1 (Real.sqrt_nonneg _)) ?_
  intro n
  dsimp only
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n).2 (Real.sqrt_nonneg _)

lemma bounded_of_tendsto {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, f n ≤ C := by
  obtain ⟨C,hC⟩ := h.bddAbove_range
  exact ⟨max C 0,le_max_right _ _,fun n => (hC (Set.mem_range_self n)).trans (le_max_left _ _)⟩

lemma ell_uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    (ell n)^5 ≤ C * fourthRoot n := by
  obtain ⟨C,hC,h⟩ := bounded_of_tendsto (ell_small 5)
  exact ⟨C,hC,fun n hn => (div_le_iff₀ (fourthRoot_pos (by positivity))).mp (h n)⟩

end
end FirstBatch.IV.ClockGrid
