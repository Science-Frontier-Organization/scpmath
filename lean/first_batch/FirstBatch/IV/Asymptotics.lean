import FirstBatch.IV.Brownian
import FirstBatch.IV.Moments
import Mathlib.Probability.Variance

/-! # From normalized moments to the variance and the passage expectation -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal

namespace FirstBatch.IV
noncomputable section

variable {Γ Ω ι : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {P : Measure Γ} {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {l : Filter ι} {X : ι → Γ → ℝ} {Y : Ω → ℝ}

lemma normalized_mean {Z : Γ → ℝ} (hZ : Integrable Z P) (c d : ℝ) :
    (∫ ω, (Z ω-c)/d ∂P) = ((∫ ω, Z ω ∂P)-c)/d := by
  rw [integral_div, integral_sub hZ (integrable_const _), integral_const,
    measureReal_univ_eq_one, one_smul]

lemma normalized_variance {Z : Γ → ℝ} (hZ : Integrable Z P) (c d : ℝ) :
    variance (fun ω => (Z ω-c)/d) P = variance Z P / d^2 := by
  have h : Integrable (fun ω => (Z ω-c)/d) P :=
    (hZ.sub (integrable_const _)).div_const _
  rw [variance_eq_integral h.aemeasurable, variance_eq_integral hZ.aemeasurable,
    normalized_mean hZ, ← integral_div]
  congr 1
  ext ω
  rw [← sub_div, sub_sub_sub_cancel_right, div_pow]

theorem moments_to_statistics (hY : Q.map Y = gaussianReal 0 1)
    (hm : MomentConvergence l P X Q Y)
    (hi : ∀ i, Measurable (X i)) (hs : ∀ i, Integrable (fun ω => X i ω ^ 2) P) :
    Tendsto (fun i => ∫ ω, X i ω ∂P) l (𝓝 0) ∧
    Tendsto (fun i => variance (X i) P) l (𝓝 1) := by
  obtain ⟨h₁,h₂⟩ := gaussian_first_second hY
  have ht₁ := hm.1 1
  have ht₂ := hm.1 2
  simp only [pow_one,h₁] at ht₁
  simp only [h₂,NNReal.coe_one] at ht₂
  refine ⟨ht₁, ?_⟩
  have ht := ht₂.sub (ht₁.pow 2)
  norm_num at ht
  simpa only [fun i => variance_def' ((memLp_two_iff_integrable_sq
    (hi i).aestronglyMeasurable).mpr (hs i)), Pi.pow_apply] using ht

variable {b : ℕ} {μ σ : ℝ} {B : Ω → Trajectory}

/-- Variance asymptotic (6.24) on the original probability space. -/
theorem log_variance_limit (hB : StandardBrownian Q B 1)
    (hm : MomentConvergence atTop (pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n 1) Q (fun ω => B ω 1)) :
    Tendsto (fun n : ℕ =>
      variance (fun ω : Sample b => L (history ω) n) (pointerLaw b) /
      (σ^2*Real.sqrt n)) atTop (𝓝 1) := by
  have h := (moments_to_statistics hB.one hm (fun n => measurable_main_one b n μ σ)
    (fun n => mainPath_integrable b n μ σ (fun x => x^2))).2
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have hi : Integrable (fun ω : Sample b => L (history ω) n) (pointerLaw b) :=
    adder_integrable b n (fun k => Real.log k)
  simp_rw [mainPath_one]
  rw [normalized_variance hi, mul_pow, fourthRoot_sq (Nat.cast_nonneg _)]

lemma arrival_one_ratio (U : History b) (hb : 0 < b) (a : ℝ) :
    arrival U hb μ σ a 1 =
    ((passage U hb (μ*a) : ℝ) - a^2) / (2*σ*a*Real.sqrt a/μ) := by
  rw [arrival, mul_one, one_pow, mul_one, div_div_eq_mul_div, mul_comm μ]

lemma arrival_integrable (hb : 0 < b) (μ σ a : ℝ) (f : ℝ → ℝ) :
    Integrable (fun ω : Sample b => f (arrival (history ω) hb μ σ a 1)) (pointerLaw b) := by
  simp_rw [arrival_one_ratio]
  exact passage_integrable hb (μ*a)
    (fun k => f (((k:ℝ)-a^2)/(2*σ*a*Real.sqrt a/μ)))

/-- (7.33) and (7.34), expressed as limits of the error and the ratio. -/
theorem passage_statistics_a (hb : 0 < b) (hB : StandardBrownian Q B 1)
    (hm : MomentConvergence atTop (pointerLaw b)
      (fun a ω => arrival (history ω) hb μ σ a 1) Q
      (fun ω => inverseLimit (doubleLimit (B ω)) 1)) :
    Tendsto (fun a : ℝ =>
      ((∫ ω, (passage (history ω) hb (μ*a) : ℝ) ∂pointerLaw b) - a^2) /
        (2*σ*a*Real.sqrt a/μ)) atTop (𝓝 0) ∧
    Tendsto (fun a : ℝ =>
      variance (fun ω : Sample b => (passage (history ω) hb (μ*a) : ℝ)) (pointerLaw b)
        / (2*σ*a*Real.sqrt a/μ)^2) atTop (𝓝 1) := by
  obtain ⟨he,hv⟩ := moments_to_statistics hB.inverse_one hm
    (fun a => measurable_arrival_one hb a μ σ)
    (fun a => arrival_integrable hb μ σ a (fun x => x^2))
  have hi (a : ℝ) := passage_integrable hb (μ*a) (fun n => (n:ℝ))
  constructor
  · apply he.congr'
    apply Eventually.of_forall
    intro a
    simp_rw [arrival_one_ratio]
    exact normalized_mean (hi a) _ _
  · apply hv.congr'
    apply Eventually.of_forall
    intro a
    simp_rw [arrival_one_ratio]
    exact normalized_variance (hi a) _ _

/-- The expectation and variance at the original level variable y in (1.11). -/
theorem passage_statistics (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hB : StandardBrownian Q B 1)
    (hm : MomentConvergence atTop (pointerLaw b)
      (fun a ω => arrival (history ω) hb μ σ a 1) Q
      (fun ω => inverseLimit (doubleLimit (B ω)) 1)) :
    Tendsto (fun y : ℝ =>
      ((∫ ω, (passage (history ω) hb y : ℝ) ∂pointerLaw b) - (y/μ)^2) /
        (y*Real.sqrt y)) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ =>
      variance (fun ω : Sample b => (passage (history ω) hb y : ℝ)) (pointerLaw b)
        / (4*σ^2*y^3/μ^5)) atTop (𝓝 1) := by
  obtain ⟨he,hv⟩ := passage_statistics_a hb hB hm
  have ha : Tendsto (fun y : ℝ => y/μ) atTop atTop := tendsto_id.atTop_div_const hμ
  constructor
  · have ht := (tendsto_const_nhds (x := 2*σ/(μ^2*Real.sqrt μ))).mul (he.comp ha)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply, mul_div_cancel₀ _ hμ.ne', Real.sqrt_div hy.le]
    have h₁ := Real.sqrt_pos.mpr hy
    have h₂ := Real.sqrt_pos.mpr hμ
    field_simp
    ring
  · apply (hv.comp ha).congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply, mul_div_cancel₀ _ hμ.ne']
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring

end
end FirstBatch.IV
