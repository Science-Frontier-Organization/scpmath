import FirstBatch.III.PriorLaw

/-! # Posterior mean and the squared-error identity, including zero samples -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FirstBatch.III.Prior

variable {a b : ℝ} {m : ℕ}

theorem betaLaw_integral (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ x, g x ∂betaLaw a b) =
      (∫ x in (0:ℝ)..1, density a b x * g x) / mass a b := by
  rw [betaLaw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (mass_pos ha hb).le,
    integral_withDensity_eq_integral_toReal_smul (density_measurable a b).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    smul_eq_mul,div_eq_inv_mul,intervalIntegral.integral_of_le zero_le_one,
    ←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by
    rw [ENNReal.toReal_ofReal (density_pos a b hx).le,smul_eq_mul]

theorem posterior_support (w : Word m) :
    ∀ᵐ x ∂posteriorLaw w, x ∈ Icc (0:ℝ) 1 := by
  unfold posteriorLaw
  split_ifs
  · apply Measure.ae_smul_measure
    rw [ae_add_measure_iff]
    simp
  · apply Measure.ae_smul_measure
    refine (ae_withDensity_iff (density_measurable _ _).ennreal_ofReal).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact fun _ => Ioo_subset_Icc_self hx

theorem posterior_expectation (w : Word m) :
    (∫ t, t ∂posteriorLaw w) = shrink w := by
  by_cases hm : m = 0
  · subst m
    rw [posteriorLaw,if_pos rfl,endpoints,integral_smul_measure,
      integral_add_measure integrable_dirac integrable_dirac,integral_dirac,integral_dirac]
    norm_num [shrink]
  rw [posteriorLaw,if_neg hm,betaLaw_integral (post_pos hm w).1 (post_pos hm w).2]
  exact posterior_mean hm w

lemma posterior_first_integrable (w : Word m) :
    Integrable (fun x => x) (posteriorLaw w) := by
  refine (integrable_const (1:ℝ)).mono' continuous_id'.aestronglyMeasurable ?_
  filter_upwards [posterior_support w] with x hx
  exact (Real.norm_of_nonneg hx.1).trans_le hx.2

lemma posterior_sq_integrable (w : Word m) (z : ℝ) :
    Integrable (fun x => (z-x)^2) (posteriorLaw w) := by
  refine (integrable_const ((|z|+1)^2)).mono'
    ((continuous_const.sub continuous_id').pow 2).aestronglyMeasurable ?_
  filter_upwards [posterior_support w] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add le_rfl ((abs_of_nonneg hx.1).trans_le hx.2))) _

/-- The exact price of a deterministic deviation from the posterior mean. -/
theorem posterior_pythagoras (w : Word m) (z : ℝ) :
    (∫ x, (z-x)^2 ∂posteriorLaw w) =
    (∫ x, (shrink w-x)^2 ∂posteriorLaw w) + (z-shrink w)^2 := by
  have e (x : ℝ) : (z-x)^2 - (shrink w-x)^2 =
      (z^2-(shrink w)^2) - 2*(z-shrink w)*x := by ring
  rw [←sub_eq_iff_eq_add',←integral_sub (posterior_sq_integrable w z)
    (posterior_sq_integrable w (shrink w))]
  simp_rw [e]
  rw [integral_sub (integrable_const _) ((posterior_first_integrable w).const_mul _),
    integral_const_mul,posterior_expectation,integral_const]
  simp
  ring

theorem posterior_mse (w : Word m) (z : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((z-x)^2) ∂posteriorLaw w) =
      (∫⁻ x, ENNReal.ofReal ((shrink w-x)^2) ∂posteriorLaw w) +
        ENNReal.ofReal ((z-shrink w)^2) := by
  have h (u : ℝ) : 0 ≤ᵐ[posteriorLaw w] (fun x => (u-x)^2) :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  rw [←ofReal_integral_eq_lintegral_ofReal (posterior_sq_integrable w z) (h z),
    ←ofReal_integral_eq_lintegral_ofReal (posterior_sq_integrable w (shrink w)) (h _),
    posterior_pythagoras,ENNReal.ofReal_add (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _)]

end FirstBatch.III.Prior
