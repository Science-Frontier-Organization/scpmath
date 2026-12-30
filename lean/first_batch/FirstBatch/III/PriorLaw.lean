import FirstBatch.III.Prior
import FirstBatch.III.Segment
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The probability measures in the Bayes proof of Theorem 7

A beta density is integrated on the open interval to avoid choosing endpoint
values for singular densities. For no observations use equal masses at zero
and one. Both the prior and the conditional laws are normalized measures.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FirstBatch.III.Prior

variable {a b : ℝ} {m : ℕ}

def mass (a b : ℝ) := ∫ x in (0:ℝ)..1, density a b x

lemma mass_pos (ha : 0 < a) (hb : 0 < b) : 0 < mass a b := normalizer_pos ha hb

def betaLaw (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (mass a b))⁻¹ •
    (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun t => ENNReal.ofReal (density a b t))

lemma density_measurable (a b : ℝ) : Measurable (density a b) :=
  (measurable_id'.pow_const _).mul ((measurable_const.sub measurable_id').pow_const _)

lemma density_pos (a b : ℝ) {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    0 < density a b x :=
  mul_pos (Real.rpow_pos_of_pos h.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr h.2) _)

lemma betaLaw_lintegral (a b : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂betaLaw a b) = (ENNReal.ofReal (mass a b))⁻¹ *
      ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (density a b x) * g x := by
  rw [betaLaw,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (density_measurable a b).ennreal_ofReal hg]
  rfl

/-- Evaluating a nonnegative continuous loss against a normalized beta law. -/
theorem betaLaw_continuous (ha : 0 < a) (hb : 0 < b) {g : ℝ → ℝ}
    (hg : Continuous g) (hn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂betaLaw a b) =
      ENNReal.ofReal ((∫ x in (0:ℝ)..1, density a b x * g x) / mass a b) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((integrable ha hb).mul_continuousOn hg.continuousOn)
  have hv : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun x => density a b x * g x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (density_pos a b hx).le (hn x hx)
  rw [betaLaw_lintegral _ _ hg.measurable.ennreal_ofReal,
    ENNReal.ofReal_div_of_pos (mass_pos ha hb),ENNReal.div_eq_inv_mul,
    intervalIntegral.integral_of_le zero_le_one,
    ←Measure.restrict_congr_set Ioo_ae_eq_Ioc,ofReal_integral_eq_lintegral_ofReal hi hv]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (ENNReal.ofReal_mul (density_pos a b hx).le).symm

theorem betaLaw_probability (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaLaw a b) := by
  constructor
  have h := betaLaw_continuous ha hb (g := fun _ => 1) continuous_const
    (fun _ _ => zero_le_one)
  simpa [mass,div_self (normalizer_pos ha hb).ne'] using h

def endpoints : Measure ℝ :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac (0:ℝ) + Measure.dirac 1)

lemma endpoints_lintegral (g : ℝ → ℝ≥0∞) :
    (∫⁻ t, g t ∂endpoints) = (2:ℝ≥0∞)⁻¹ * (g 0 + g 1) := by
  rw [endpoints,lintegral_smul_measure,smul_eq_mul,lintegral_add_measure,
    lintegral_dirac,lintegral_dirac]

instance endpoints_probability : IsProbabilityMeasure endpoints := by
  constructor
  simp [endpoints,ENNReal.inv_two_add_inv_two]

def parameter (x : ℝ) : Prob := ⟨intervalClip 0 1 x,clip_mem zero_le_one x⟩

lemma parameter_measurable : Measurable parameter :=
  (continuous_clip 0 1).measurable.subtype_mk

lemma parameter_eq {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : (parameter x).val = x := clip_eq h

/-- Symmetric beta prior with parameters √m/2 for m>0, endpoint prior for m=0. -/
def prior (m : ℕ) : Measure Prob :=
  (if m = 0 then endpoints else betaLaw (alpha m) (alpha m)).map parameter

def posteriorLaw (w : Word m) : Measure ℝ :=
  if m = 0 then endpoints else betaLaw (postA w) (postB w)

lemma alpha_pos (hm : m ≠ 0) : 0 < alpha m := by unfold alpha; positivity

lemma post_pos (hm : m ≠ 0) (w : Word m) : 0 < postA w ∧ 0 < postB w :=
  ⟨add_pos_of_pos_of_nonneg (alpha_pos hm) (Nat.cast_nonneg _),
    add_pos_of_pos_of_nonneg (alpha_pos hm) (Nat.cast_nonneg _)⟩

instance prior_probability (m : ℕ) : IsProbabilityMeasure (prior m) := by
  unfold prior
  split_ifs with hm
  · exact isProbabilityMeasure_map parameter_measurable.aemeasurable
  · haveI := betaLaw_probability (alpha_pos hm) (alpha_pos hm)
    exact isProbabilityMeasure_map parameter_measurable.aemeasurable

instance posterior_probability (w : Word m) : IsProbabilityMeasure (posteriorLaw w) := by
  unfold posteriorLaw
  split_ifs with hm
  · infer_instance
  · exact betaLaw_probability (post_pos hm w).1 (post_pos hm w).2

end FirstBatch.III.Prior
