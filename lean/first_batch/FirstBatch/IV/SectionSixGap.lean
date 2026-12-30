import FirstBatch.IV.SectionSixCenter
import FirstBatch.IV.SectionSixScale

/-! # Equation (6.22). Comparing the original and Poisson variances -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {b n : ℕ} {μ v : ℝ} {T : ℕ → Measure (Sample b × Ω)}

open Comparison

lemma UniformCouplings.centered_log (h : UniformCouplings b P A T)
    (p : Process P A volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 2 ≤ n →
      norm₂ (T n) (error b n A (T n)) ≤ C * Real.log n ^ 5 := by
  obtain ⟨C,hC,hg⟩ := h.centered_norm p
  have hs := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨C * (2 + (Real.log 2)⁻¹)^5,by positivity,fun n hn => ?_⟩
  rw [mul_assoc,← mul_pow]
  exact (hg n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ell_pos n).le
    (log_scale hn) _) hC)

theorem UniformCouplings.equation622_bound (h : UniformCouplings b P A T)
    (p : Process P A volume) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 2 ≤ n →
      |rawVar b n - V P A (clock b (n+1))| ≤
        C * (fourthRoot n * Real.log n ^ 5 + Real.log n ^ 10) := by
  obtain ⟨D,hD,hd⟩ := h.centered_log p
  let K := 66 * factor b
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (factor_nonneg _)
  refine ⟨D^2 + 2*K*D,by positivity,fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  have hr : 0 < fourthRoot n := fourthRoot_pos (by positivity)
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have hu := hd n hn
  have hv := centered_scale p hb hn'
  refine (h.equation621 p n).2.2.2.trans ?_
  refine (add_le_add (pow_le_pow_left₀ (norm₂_nonneg ..) hu 2)
    (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
      hu (norm₂_nonneg ..) (by positivity))).trans ?_
  change (D * Real.log n ^ 5)^2 + 2 * (K * fourthRoot n) * (D * Real.log n ^ 5) ≤ _
  have h₁ : 0 ≤ D^2 * fourthRoot n * Real.log n ^ 5 := by positivity
  have h₂ : 0 ≤ 2*K*D * Real.log n ^ 10 := by positivity
  linarith

theorem UniformCouplings.equation622 (h : UniformCouplings b P A T)
    (p : Process P A volume) (hb : 0 < b) :
    (fun n : ℕ => rawVar b n - V P A (clock b (n+1))) =O[atTop]
      (fun n => fourthRoot n * Real.log n ^ 5 + Real.log n ^ 10) := by
  obtain ⟨C,hC,hg⟩ := h.equation622_bound p hb
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (hg n hn).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

end
end FirstBatch.IV
