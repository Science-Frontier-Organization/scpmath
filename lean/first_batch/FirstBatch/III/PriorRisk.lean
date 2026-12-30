import FirstBatch.III.PriorUpdate
import FirstBatch.III.PriorMoments
import FirstBatch.III.Minimax
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Bayes risk identity for arbitrary Borel randomized outputs

The nonnegative integral allows infinite losses. Tonelli's theorem transfers
the posterior identity to randomized decisions without moment conditions.
-/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace FirstBatch.III.Prior

variable {L : ℝ} {m : ℕ}

def sqLoss (L t z : ℝ) := ENNReal.ofReal (Loss.square (L * |z-t|))

theorem sqLoss_measurable (L : ℝ) : Measurable (Function.uncurry (sqLoss L)) :=
  (Loss.square.mono.measurable.comp
    (continuous_const.mul (continuous_snd.sub continuous_fst).abs).measurable).ennreal_ofReal

theorem sqLoss_eq (hL : 0 ≤ L) (t z : ℝ) :
    sqLoss L t z = ENNReal.ofReal (L^2) * ENNReal.ofReal ((z-t)^2) := by
  rw [sqLoss,Loss.square_apply (mul_nonneg hL (abs_nonneg _)),mul_pow,sq_abs,
    ENNReal.ofReal_mul (sq_nonneg _)]

theorem expectedLoss_measurable (L : ℝ) (u : Random) :
    Measurable (fun t => expectedLoss Loss.square L t u) :=
  (sqLoss_measurable L).lintegral_prod_right'

theorem expectedLoss_point (L t z : ℝ) :
    expectedLoss Loss.square L t (Random.point z) = sqLoss L t z :=
  lintegral_dirac z (sqLoss L t)

theorem posterior_point (hL : 0 ≤ L) (w : Word m) (z : ℝ) :
    (∫⁻ t, sqLoss L t z ∂posteriorLaw w) =
      (∫⁻ t, sqLoss L t (shrink w) ∂posteriorLaw w) + sqLoss L (shrink w) z := by
  simp_rw [sqLoss_eq hL]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,posterior_mse,mul_add]

theorem posterior_random (hL : 0 ≤ L) (w : Word m) (u : Random) :
    (∫⁻ t, expectedLoss Loss.square L t u ∂posteriorLaw w) =
      (∫⁻ t, expectedLoss Loss.square L t (Random.point (shrink w)) ∂posteriorLaw w) +
        expectedLoss Loss.square L (shrink w) u := by
  change (∫⁻ t, ∫⁻ z, sqLoss L t z ∂u.law ∂posteriorLaw w) = _
  rw [lintegral_lintegral_swap (sqLoss_measurable L).aemeasurable]
  rw [show (fun z => ∫⁻ t, sqLoss L t z ∂posteriorLaw w) = _ from
    funext (posterior_point hL w)]
  simp_rw [expectedLoss_point]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  rfl

/-- The expectation of the original, unprojected risk under the prior. -/
def bayesRisk (L : ℝ) (A : BernRule m) : ℝ≥0∞ :=
  ∫⁻ t, rawBern Loss.square L A t ∂prior m

theorem risk_measurable (L : ℝ) (A : BernRule m) :
    Measurable (fun t => rawBern Loss.square L A t) :=
  Finset.measurable_sum _ fun w _ => (likelihood_measurable w).mul
    ((expectedLoss_measurable L (A w)).comp measurable_subtype_coe)

/-- First draw the observed string from the predictive distribution, then
average the decision's risk against the corresponding posterior law. -/
theorem conditional_risk (L : ℝ) (A : BernRule m) :
    bayesRisk L A = ∑ w, predictive w *
      ∫⁻ t, expectedLoss Loss.square L t (A w) ∂posteriorLaw w := by
  let f (w : Word m) (t : Prob) := likelihood w t * expectedLoss Loss.square L t.val (A w)
  have mf (w) : Measurable (f w) := (likelihood_measurable w).mul
    ((expectedLoss_measurable L (A w)).comp measurable_subtype_coe)
  change (∫⁻ t, ∑ w : Word m, f w t ∂prior m) = _
  rw [lintegral_finset_sum univ fun w _ => mf w]
  exact sum_congr rfl fun w _ => update w (expectedLoss_measurable L (A w))

/-- Exact Bayes excess risk for every randomized competitor and every m. -/
theorem decomposition (hL : 0 ≤ L) (A : BernRule m) :
    bayesRisk L A = bayesRisk L (binomialRule m) +
      ∑ w, predictive w * expectedLoss Loss.square L (shrink w) (A w) := by
  rw [conditional_risk,conditional_risk,←sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [posterior_random hL,mul_add]
  rfl

theorem bayes_optimal (hL : 0 ≤ L) (A : BernRule m) :
    bayesRisk L (binomialRule m) ≤ bayesRisk L A := by
  rw [decomposition hL A]
  exact le_add_of_nonneg_right bot_le

end FirstBatch.III.Prior
