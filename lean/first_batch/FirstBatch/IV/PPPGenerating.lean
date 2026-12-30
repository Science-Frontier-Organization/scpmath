import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! # The probability generating function of the Poisson distribution

Working in the closed complex unit disk gives both the void probability
at zero and the whole distribution by uniqueness of Fourier transforms. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
noncomputable section

lemma poisson_singleton (v : ℝ≥0) (k : ℕ) :
    poissonMeasure v {k} = ENNReal.ofReal (poissonPMFReal v k) := by
  rw [poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

lemma poisson_zero (v : ℝ≥0) :
    poissonMeasure v {0} = ENNReal.ofReal (Real.exp (-(v:ℝ))) := by
  simp [poisson_singleton,poissonPMFReal]

lemma integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℂ} (hf : Measurable f) (hb : ∀ ω, ‖f ω‖ ≤ 1) : Integrable f P :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)

lemma norm_pow_one {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) : ‖z^k‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hz

lemma poisson_pgf (v : ℝ≥0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∫ k, z^k ∂poissonMeasure v) = Complex.exp ((v:ℂ)*(z-1)) := by
  have hi : Integrable (fun n : ℕ => z^n) (poissonMeasure v) :=
    integrable_bounded (measurable_of_countable _) (norm_pow_one hz)
  rw [integral_countable' hi]
  have he : HasSum (fun k : ℕ => ((v:ℂ)*z)^k / (k.factorial:ℂ))
      (Complex.exp ((v:ℂ)*z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ _
  calc
    _ = ∑' k : ℕ, Complex.exp (-(v:ℂ)) * (((v:ℂ)*z)^k/(k.factorial:ℂ)) := by
      refine tsum_congr fun k => ?_
      rw [Measure.real,poisson_singleton,ENNReal.toReal_ofReal poissonPMFReal_nonneg,
        Complex.real_smul,poissonPMFReal,Complex.ofReal_div,Complex.ofReal_mul,
        Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_natCast,mul_pow]
      ring
    _ = _ := by
      rw [tsum_mul_left,he.tsum_eq,← Complex.exp_add]
      congr 1
      ring

lemma poisson_of_pgf {P : Measure ℕ} [IsProbabilityMeasure P] (v : ℝ≥0)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → (∫ k, z^k ∂P) = Complex.exp ((v:ℂ)*(z-1))) :
    P = poissonMeasure v := by
  let cast := fun k : ℕ => (k:ℝ)
  have mc : Measurable cast := measurable_of_countable _
  have he : P.map cast = (poissonMeasure v).map cast := by
    apply Measure.ext_of_charFun
    funext t
    let z := Complex.exp ((t:ℂ)*Complex.I)
    have hz : ‖z‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I t).le
    have hp (k : ℕ) : Complex.exp ((t:ℂ) * (cast k : ℂ) * Complex.I) = z^k := by
      unfold z cast
      rw [Complex.ofReal_natCast,← Complex.exp_nat_mul]
      congr 1
      ring
    rw [charFun_apply_real,charFun_apply_real,integral_map mc.aemeasurable
      (by apply Continuous.aestronglyMeasurable; fun_prop),integral_map mc.aemeasurable
      (by apply Continuous.aestronglyMeasurable; fun_prop)]
    simp_rw [hp]
    exact (h z hz).trans (poisson_pgf v hz).symm
  have ht := congrArg (Measure.map (fun x : ℝ => ⌊x⌋₊)) he
  have hcast : (fun x : ℝ => ⌊x⌋₊) ∘ cast = id := by funext k; simp [cast]
  have mf : Measurable (fun x : ℝ => ⌊x⌋₊) := Nat.floor_mono.measurable
  rw [Measure.map_map mf mc,Measure.map_map mf mc,
    hcast,Measure.map_id,Measure.map_id] at ht
  exact ht

end
end FirstBatch.IV.Poisson.PPP
