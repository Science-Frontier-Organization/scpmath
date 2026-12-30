import FirstBatch.V.Variance
import FirstBatch.V.Sandwich

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

variable (μ : Measure α) [IsProbabilityMeasure μ]
variable {X Z : α → ℝ} {h M : ℝ} {i j n : ℕ}

include μ in
theorem Cost.height (c : Cost X h) : 1 ≤ h := by
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (show μ Set.univ ≠ 0 by simp)
  exact (c.lo x).trans (c.hi x)

/-- Lemma 5.1 on the canonical i.i.d. product. No within-pair independence,
bounded reward assumption or finite-support hypothesis. -/
theorem lemma51 (c : Cost X h) (hh : 3*h < M) (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    let W := stopped X Z M
    (∫ w, W w ∂iid μ) = (∫ x, Z x ∂μ) ∧
    variance W (iid μ) = (∫ w, (Z (w 0)-Z (w 1))^2 / (2*done X M w) ∂iid μ) ∧
    variance Z μ * (∫ x, X x ∂μ) / (M+2*h) ≤ variance W (iid μ) ∧
    variance W (iid μ) ≤ variance Z μ * (∫ x, X x ∂μ) / (M-3*h) := by
  have hp := c.height μ
  have hm : 0 ≤ M := by linarith
  have b := weighted_mean μ c hm hh.le hz
  rw [mean_cost_diff μ c mz hz,mul_comm (∫ x, X x ∂μ),
    ←stopped_var μ c hm (by linarith) mz hz] at b
  refine ⟨(unbiased μ c hm (by linarith) mz (hz.integrable one_le_two)).2,?_,
    (div_le_iff₀ (by linarith)).mpr (by simpa only [mul_comm (M+2*h)] using b.2),
    (le_div_iff₀ (by linarith)).mpr (by rw [mul_comm]; exact b.1)⟩
  rw [stopped_var μ c hm (by linarith) mz hz]
  simp only [diff,div_mul_eq_div_div]

theorem variance_upper (c : Cost X h) (hh : 4*h ≤ M) (mz : Measurable Z)
    (hz : MemLp Z 2 μ) {a : ℝ} (hZ : ∫ x, Z x ^ 2 ∂μ ≤ a) (hX : ∫ x, X x ∂μ ≤ 2*a) :
    variance (stopped X Z M) (iid μ) ≤ 8*a^2/M := by
  have hp := c.height μ
  have hm : 0 < M := by linarith
  have vz := var_nonneg μ Z
  have hza : variance Z μ ≤ a := by rw [var_eq μ hz]; linarith [sq_nonneg (∫ x, Z x ∂μ)]
  have i := (lemma51 μ c (by linarith : 3*h < M) mz hz).2.2.2
  apply i.trans
  apply (div_le_div_iff₀ (by linarith) hm).mpr
  have r : variance Z μ * (∫ x, X x ∂μ) ≤ a * (2*a) :=
    (mul_le_mul_of_nonneg_left hX vz).trans (mul_le_mul_of_nonneg_right hza (by linarith))
  linarith [mul_le_mul_of_nonneg_right r hm.le,
    mul_le_mul_of_nonneg_right hh (sq_nonneg a)]

#print axioms lemma51
#print axioms variance_upper

end
end FirstBatch.V
