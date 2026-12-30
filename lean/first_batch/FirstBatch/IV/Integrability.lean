import FirstBatch.IV.PPPMoments
import FirstBatch.IV.PPPTriangle
import Mathlib.Analysis.PSeries

namespace FirstBatch.IV.Poisson.Integrability
open MeasureTheory ProbabilityTheory Real PPP
open scoped ENNReal NNReal
noncomputable section

/-! A caveat to Appendix A.3. On the Poisson(1) count space
the functional below is integrable, while both the positive and the
negative parts of its product with the count have infinite expectation.
In particular this isn't just a choice of finite versus extended integrals. -/

def weight (k : ℕ) := Real.exp 1 * k.factorial / ((k:ℝ)+1)^2
def signed (k : ℕ) := if k % 2 = 0 then weight k else -weight k
def product (k : ℕ) := (k:ℝ) * signed k

lemma nonneg (k : ℕ) : 0 ≤ weight k := by unfold weight; positivity

lemma normalize (k : ℕ) : weight k * poissonPMFReal 1 k = 1 / ((k:ℝ)+1)^2 := by
  have pos : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  simp only [weight,poissonPMFReal,NNReal.coe_one,one_pow,mul_one,Real.exp_neg]
  have e := Real.exp_pos 1
  field_simp
  ring

lemma abs_signed (k) : |signed k| = weight k := by
  unfold signed
  split <;> simp [abs_of_nonneg (nonneg k)]

theorem weight_integrable : Integrable weight (poissonMeasure 1) := by
  have b := (summable_nat_add_iff (f:=fun k : ℕ => 1 / (k:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))
  have s : Summable (fun k => weight k * poissonPMFReal 1 k) := by
    simpa only [Nat.cast_add,Nat.cast_one,normalize] using b
  exact (integral_poisson_of_series _ nonneg s.hasSum).1

theorem signed_integrable : Integrable signed (poissonMeasure 1) := by
  refine weight_integrable.mono' (measurable_of_countable _).aestronglyMeasurable ?_
  exact ae_of_all _ fun k => by simp [Real.norm_eq_abs,abs_signed]

lemma finite_sum {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure 1)) (h : ∀ k, 0 ≤ f k) :
    Summable (fun k => f k * poissonPMFReal 1 k) := by
  have h0 : (0:ℕ → ℝ) ≤ᵐ[poissonMeasure 1] f := ae_of_all _ h
  have b := (hasFiniteIntegral_iff_ofReal h0).mp hf.2
  rw [lintegral_countable'] at b
  refine (ENNReal.summable_toReal b.ne).congr ?_
  intro k
  rw [poisson_singleton,ENNReal.toReal_mul,ENNReal.toReal_ofReal (h k),
    ENNReal.toReal_ofReal poissonPMFReal_nonneg]

theorem divergence (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (q : ℕ) (l : 1 ≤ q) (u : q ≤ 2)
    (eq : ∀ j, f (2*j+q) = ((2*j+q:ℕ):ℝ) * weight (2*j+q)) :
    ¬ Integrable f (poissonMeasure 1) := by
  intro good
  have sub := (finite_sum good hf).comp_injective
    (show Function.Injective (fun j : ℕ => 2*j+q) by intro j m e; dsimp at e; omega)
  apply Real.not_summable_one_div_natCast
  rw [←summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (sub.mul_left 9)
  intro j
  simp only [Function.comp_apply,eq,mul_assoc,normalize]
  let k := 2*j+q
  have a : (j:ℝ) + 1 ≤ k := by exact_mod_cast (show j+1 ≤ k by unfold k; omega)
  have b : (k:ℝ) + 1 ≤ 3*((j:ℝ) + 1) := by exact_mod_cast
    (show k+1 ≤ 3*(j+1) by unfold k; omega)
  change 1 / ((j+1:ℕ):ℝ) ≤ 9 * ((k:ℝ) * (1 / ((k:ℝ)+1)^2))
  push_cast
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ (j:ℝ)+1 by positivity),
    pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+1 by positivity) b 2]

#print axioms signed_integrable
#print axioms divergence
end
end FirstBatch.IV.Poisson.Integrability
