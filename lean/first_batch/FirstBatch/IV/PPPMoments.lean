import FirstBatch.IV.PPPGenerating
import Mathlib.Tactic.FieldSimp

/-! # First and exponential moments of a Poisson variable

The proofs allow the parameter to vanish. An exponential tilt just
multiplies the parameter by the exponential of the tilting argument. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
noncomputable section

lemma integral_poisson_of_series (v : ℝ≥0) {f : ℕ → ℝ} {a : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hs : HasSum (fun k => f k * poissonPMFReal v k) a) :
    Integrable f (poissonMeasure v) ∧ (∫ k, f k ∂poissonMeasure v) = a := by
  have hn (k : ℕ) : 0 ≤ f k * poissonPMFReal v k := mul_nonneg (hf k) poissonPMFReal_nonneg
  have ha : 0 ≤ a := hs.tsum_eq ▸ tsum_nonneg hn
  have he : (∫⁻ k, ENNReal.ofReal (f k) ∂poissonMeasure v) = ENNReal.ofReal a := by
    rw [lintegral_countable',← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg hn hs.summable]
    exact tsum_congr fun k => by rw [poisson_singleton,ENNReal.ofReal_mul (hf k)]
  have hm := (measurable_of_countable f).aestronglyMeasurable (μ := poissonMeasure v)
  have h₀ : (0 : ℕ → ℝ) ≤ᵐ[poissonMeasure v] f := ae_of_all _ hf
  constructor
  · exact ⟨hm,(hasFiniteIntegral_iff_ofReal h₀).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae h₀ hm,he,ENNReal.toReal_ofReal ha]

theorem poisson_first_moment (v : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure v) ∧
    (∫ n, (n:ℝ) ∂poissonMeasure v) = v := by
  apply integral_poisson_of_series v Nat.cast_nonneg
  rw [← hasSum_nat_add_iff' 1]
  have he (n : ℕ) : ((n+1:ℕ):ℝ)*poissonPMFReal v (n+1) = v * poissonPMFReal v n := by
    rw [poissonPMFReal,poissonPMFReal,Nat.factorial_succ,pow_succ,Nat.cast_mul]
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero,he]
  simpa only [mul_one] using (poissonPMFRealSum v).mul_left (v:ℝ)

theorem poisson_mgf (v : ℝ≥0) (a : ℝ) :
    Integrable (fun n : ℕ => exp (n*a)) (poissonMeasure v) ∧
    (∫ n, exp (n*a) ∂poissonMeasure v) = exp (v*(exp a - 1)) := by
  apply integral_poisson_of_series v (fun n => (exp_pos _).le)
  let u : ℝ≥0 := ⟨v*exp a,mul_nonneg v.coe_nonneg (exp_pos _).le⟩
  have hm : exp (v*(exp a-1))*exp (-(v*exp a)) = exp (-(v:ℝ)) := by
    rw [← exp_add]
    congr 1
    ring
  have he (n : ℕ) : exp (n*a) * poissonPMFReal v n =
      exp (v*(exp a-1)) * poissonPMFReal u n := by
    rw [poissonPMFReal,poissonPMFReal,exp_nat_mul,show (u:ℝ)=v*exp a from rfl,
      mul_pow,← hm]
    ring
  simp_rw [he]
  simpa only [mul_one] using (poissonPMFRealSum u).mul_left (exp (v*(exp a-1)))

end
end FirstBatch.IV.Poisson.PPP
