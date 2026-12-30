import FirstBatch.IV.SectionSixAsymptotic
import FirstBatch.IV.SectionSixMarginal

/-!
# IV. Quantitative comparison in §6.4 and the fixed-time law in §6.7

`UniformCouplings.equation621` gives the centered decomposition, exact
covariance identity and Cauchy-Schwarz estimate. Here we instantiate
the complete argument with an actual homogeneous Poisson process.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {b n : ℕ} {μ v : ℝ} {T : ℕ → Measure (Sample b × Ω)}
open Comparison

theorem Poisson.Process.section_six (p : Process P A volume) (r : Rates P A μ v)
    (hb : 0 < b) :
    (∃ T, UniformCouplings b P A T ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, norm₂ (T n) (error b n A (T n)) ≤ C * ell n ^ 5) ∧
    ((fun n : ℕ => rawVar b n - V P A (clock b (n+1))) =O[atTop]
      (fun n => fourthRoot n * Real.log n ^ 5 + Real.log n ^ 10)) ∧
    ((fun n : ℕ => V P A (clock b (n+1)) - 2*v * Real.sqrt ((b:ℝ)*(n+1))) =O[atTop]
      (fun n => fourthRoot n)) ∧
    Tendsto (fun n : ℕ => rawVar b n / (volatility b v ^ 2 * Real.sqrt n)) atTop (𝓝 1) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n =>
      marginalLaw b n (drift b μ) (volatility b v) t) atTop
        (𝓝 (probabilityLaw (gaussianReal 0 (Real.sqrt t).toNNReal) inferInstance)) := by
  obtain ⟨T,h⟩ := p.proposition51 hb
  exact ⟨⟨T,h,h.centered_norm p⟩,h.equation622 p hb,p.equation623 r hb,
    h.equation624 p r hb,fun _ ht => p.equation629 r hb ht⟩

/-- No process, rates or convergence assumption is needed to obtain the
explicit variance remainder and all fixed-time marginals. -/
theorem section_six_exists :
    ∃ μ v : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < v ∧ ∀ b : ℕ, 0 < b →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        |rawVar b n - volatility b v ^ 2 * Real.sqrt n| ≤
          C * (fourthRoot n * Real.log n ^ 5)) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n =>
        marginalLaw b n (drift b μ) (volatility b v) t) atTop
          (𝓝 (probabilityLaw (gaussianReal 0 (Real.sqrt t).toNNReal) inferInstance))) := by
  obtain ⟨Ω,m,P,A,hP,h⟩ := process_exists
  obtain ⟨μ,v,g⟩ := Grid.absolute_exist
  refine ⟨μ,v,g.strict.1,g.strict.2.1,g.strict.2.2,fun b hb => ?_⟩
  obtain ⟨T,c⟩ := h.proposition51 hb
  exact ⟨c.raw_variance_error h (h.rates g) hb,fun _ ht => g.equation629 hb ht⟩

#print axioms UniformCouplings.equation621
#print axioms Poisson.Process.section_six
#print axioms section_six_exists
end
end FirstBatch.IV
