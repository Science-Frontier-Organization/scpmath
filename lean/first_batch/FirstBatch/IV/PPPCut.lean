import FirstBatch.IV.PPPCutExp

/-! # Lemma 3.1 for the continuous Poisson model

For every real p ≥ 1 the same constant applies to all cut positions, all
window lengths and all intensities between area and twice area. The proof
also covers positive exponents below one in the moment estimate. -/

namespace FirstBatch.IV.Poisson
open MeasureTheory Real
open scoped ENNReal
noncomputable section

def cutBound (p : ℝ) := (p^p * (129:ℝ))^(p⁻¹)

lemma cutBound_pos {p : ℝ} (hp : 0 < p) : 0 < cutBound p :=
  rpow_pos_of_pos (mul_pos (rpow_pos_of_pos hp p) (by norm_num)) _

lemma Cut.rpow_le_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    x ^ p ≤ p ^ p * Real.exp x := by
  have hm : x ≤ p * Real.exp (x/p) := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (by linarith [Real.add_one_le_exp (x/p)])
  refine (rpow_le_rpow hx hm hp.le).trans_eq ?_
  rw [mul_rpow hp.le (exp_pos _).le,← Real.exp_mul,div_mul_cancel₀ _ hp.ne']

namespace Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {s u t p : ℝ}

lemma integrable_defect_rpow (h : Process P A ρ) (hr : Intensity ρ)
    (hs : s ≤ u) (ht : u ≤ t) (hp : 0 < p) :
    Integrable (fun ω => ‖defect A ω s u t‖ ^ p) P := by
  refine ((h.integrable_exp_defect hr hs ht).const_mul (p^p)).mono'
    ((h.defect_measurable hs ht).norm.pow_const p).aestronglyMeasurable ?_
  filter_upwards [h.defect_nonneg hs ht] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs,abs_of_nonneg hω]
  exact Cut.rpow_le_exp hω hp

theorem defect_moment_real (h : Process P A ρ) (hr : Intensity ρ)
    (hs : s ≤ u) (ht : u ≤ t) (hp : 0 < p) :
    (∫ ω, ‖defect A ω s u t‖ ^ p ∂P) ≤ p ^ p * 129 := by
  refine (integral_mono_ae (h.integrable_defect_rpow hr hs ht hp)
    ((h.integrable_exp_defect hr hs ht).const_mul (p^p)) ?_).trans ?_
  · filter_upwards [h.defect_nonneg hs ht] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg hω]
    exact Cut.rpow_le_exp hω hp
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.exp_defect hr hs ht) (rpow_nonneg hp.le p)

/-- Lemma 3.1, equation (3.5), as a bound on the actual Lᵖ seminorm. -/
theorem lemma31 (h : Process P A ρ) (hr : Intensity ρ)
    (hs : s ≤ u) (ht : u ≤ t) (hp : 1 ≤ p) :
    MemLp (fun ω => defect A ω s u t) (ENNReal.ofReal p) P ∧
    eLpNorm (fun ω => defect A ω s u t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (cutBound p) := by
  have h₀ : 0 < p := zero_lt_one.trans_le hp
  have h₁ := ENNReal.ofReal_ne_zero_iff.mpr h₀
  have hm : MemLp (fun ω => defect A ω s u t) (ENNReal.ofReal p) P := by
    rw [← integrable_norm_rpow_iff (h.defect_measurable hs ht).aestronglyMeasurable
      h₁ ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal h₀.le]
    exact h.integrable_defect_rpow hr hs ht h₀
  refine ⟨hm,?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm h₁ ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal h₀.le]
  exact ENNReal.ofReal_le_ofReal (rpow_le_rpow
    (integral_nonneg (fun _ => rpow_nonneg (norm_nonneg _) _))
    (h.defect_moment_real hr hs ht h₀) (inv_nonneg.mpr h₀.le))

end Process
end
end FirstBatch.IV.Poisson
