import FirstBatch.IV.PPPTiltExpect
import FirstBatch.IV.AnnealedLimit
import Mathlib.Analysis.Convex.Integral

/-! # The Jensen and entropy comparison, equations (3.43)–(3.45) -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {s T : ℝ}

theorem eq344 (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Integrable (fun ω => Real.log (L A T s ω)) (tilted P A T s) ∧
    (∫ ω, Real.log (L A T s ω) ∂tilted P A T s) =
      (1+s)*Real.log (1+s)*volume.real (strip T) - s * volume.real (strip T) := by
  haveI := tilted_prob h T hs
  have hp := tilted_process h T hs
  have hr := intensity_ok T hs'
  have hm := (M_L₂ hp hr T).integrable (by norm_num)
  have hi := hm.mul_const (Real.log (1+s))
  simp_rw [L,ratio,Real.log_exp]
  refine ⟨hi.sub (integrable_const _),?_⟩
  rw [integral_sub hi (integrable_const _),integral_mul_const,M_mean hp hr,
    intensity_strip T hs,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  ring

/-- Exponentiating after subtracting the log likelihood ratio recovers
the untilted expectation. Positivity of the likelihood is pointwise. -/
lemma cancel_tilt (h : Process P A volume) (T s : ℝ) :
    Integrable (fun ω => exp (F A ω T - Real.log (L A T s ω))) (tilted P A T s) ∧
    (∫ ω, exp (F A ω T - Real.log (L A T s ω)) ∂tilted P A T s) =
      ∫ ω, exp (F A ω T) ∂P := by
  have he (ω : Ω) : L A T s ω * exp (F A ω T - Real.log (L A T s ω)) = exp (F A ω T) := by
    rw [exp_sub,exp_log (L_pos _ _ _ _),mul_div_cancel₀ _ (L_pos _ _ _ _).ne']
  rw [tilted,weighted_integrable (L_measurable h T s) (L_nonneg _ _ _),
    weighted_integral (L_measurable h T s) (L_nonneg _ _ _)]
  simp_rw [he]
  exact ⟨h.logZ_exp_integrable intensity_volume le_rfl T,trivial⟩

theorem eq343 (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    mean P A T s - (∫ ω, Real.log (L A T s ω) ∂tilted P A T s) ≤
      Real.log (∫ ω, exp (F A ω T) ∂P) := by
  haveI := tilted_prob h T hs
  have hi := (tilted_F_L₂ h T hs hs').integrable (by norm_num)
  have hj := (eq344 h T hs hs').1
  have hk : Integrable (fun ω => F A ω T - Real.log (L A T s ω)) (tilted P A T s) := hi.sub hj
  obtain ⟨he,hu⟩ := cancel_tilt h T s
  have hh := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ (fun _ => Set.mem_univ _)) hk he
  rw [integral_sub hi hj,hu] at hh
  exact (Real.le_log_iff_exp_le ((exp_pos _).trans_le hh)).mpr hh

def bracket (s : ℝ) := d₁*s - (1+s)*Real.log (1+s) + s

theorem eq345 (h : Process P A volume) (ht : 0 ≤ T) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    m P A T + bracket s * volume.real (strip T) ≤ Real.log (Real.cosh T) := by
  have he := eq343 h T hs hs'
  rw [(eq344 h T hs hs').2,h.exp_mean ht] at he
  unfold bracket
  linarith [eq341 h T hs hs']

lemma bracket_lower (hs : 0 ≤ s) : s*(d₁-s) ≤ bracket s := by
  have hp : 0 < 1+s := by positivity
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
  unfold bracket
  linarith

def ε₀ := min 1 (d₁/2)

lemma ε₀_pos : 0 < ε₀ := lt_min zero_lt_one (half_pos d₁_pos)
lemma ε₀_le : ε₀ ≤ 1 := min_le_left _ _

lemma bracket_pos : 0 < bracket ε₀ := by
  have hs : ε₀ < d₁ := (min_le_right _ _).trans_lt (half_lt_self d₁_pos)
  exact (mul_pos ε₀_pos (sub_pos.mpr hs)).trans_le (bracket_lower ε₀_pos.le)

end
end FirstBatch.IV.Poisson.AddOne
