import FirstBatch.IV.PPPTiltDeriv

/-! # The derivative is the integral of the expected add-one cost -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {s : ℝ}

lemma score_cov (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ ω, score A T s ω * F A ω T ∂tilted P A T s) =
      cov (tilted P A T s) (M A T) (fun ω => F A ω T) / (1+s) := by
  haveI := tilted_prob h T hs
  have hi := tilted_F_L₂ h T hs hs'
  have hm := M_L₂ (tilted_process h T hs) (intensity_ok T hs') T
  have hf := hi.integrable (by norm_num)
  have he := M_mean (tilted_process h T hs) (intensity_ok T hs') T
  rw [intensity_strip T hs] at he
  have hp : 0 < 1+s := by positivity
  have hmf : Integrable (fun ω => M A T ω * F A ω T) (tilted P A T s) := hm.integrable_mul hi
  simp_rw [score,sub_mul,div_mul_eq_mul_div,cov]
  rw [integral_sub (hmf.div_const _) (hf.const_mul _),
    integral_div,integral_const_mul,he]
  field_simp
  ring

def derivative (P : Measure Ω) (A : ℕ → Ω → Cloud) (T s : ℝ) :=
  ∫ z in strip T, ∫ ω, gain T z (A (level T) ω) ∂tilted P A T s

lemma derivative_cov (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    cov (tilted P A T s) (M A T) (fun ω => F A ω T) / (1+s) = derivative P A T s := by
  haveI := tilted_prob h T hs
  have he := (gain_cov (tilted_process h T hs) (intensity_ok T hs') T).2
  rw [he,intensity_restrict T hs,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem eq340 (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    HasDerivAt (mean P A T)
      (∫ z in strip T, ∫ ω, gain T z (A (level T) ω) ∂tilted P A T s) s := by
  have hh := mean_deriv h T hs hs'
  rw [score_cov h T hs hs',derivative_cov h T hs hs'] at hh
  exact hh

lemma derivative_lower (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    d₁ * volume.real (strip T) ≤ derivative P A T s := by
  haveI := tilted_prob h T hs
  have ht := tilted_process h T hs
  have hi := intensity_ok T hs'
  have hl := gain_cov_le (T := T) ht hi (fun _ hz => uniform_gain ht hi hz)
  rw [intensity_strip T hs] at hl
  rw [← derivative_cov h T hs hs',le_div_iff₀ (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl) hl

theorem eq341 (h : Process P A volume) (T : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    m P A T + d₁ * s * volume.real (strip T) ≤ mean P A T s := by
  have h₀ : mean P A T 0 = m P A T := by rw [mean,tilted_zero]
  rcases hs.eq_or_lt with rfl | hs
  · simp [h₀]
  have hc : ContinuousOn (mean P A T) (Set.Icc 0 s) :=
    fun x hx => (eq340 h T hx.1 (hx.2.trans hs')).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (mean P A T) (derivative P A T) hs hc
    (fun y hy => eq340 h T hy.1.le (hy.2.le.trans hs'))
  have hb := derivative_lower h T hx.1.le (hx.2.le.trans hs')
  rw [he,h₀,sub_zero,le_div_iff₀ hs] at hb
  linarith

end
end FirstBatch.IV.Poisson.AddOne
