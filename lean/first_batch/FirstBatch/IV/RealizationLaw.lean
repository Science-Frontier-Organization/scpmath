import FirstBatch.IV.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal FirstBatch.IV.Poisson

namespace FirstBatch.IV.Realization
noncomputable section

variable {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : Ω → Sample b} {μ σ v : ℝ} {ι : Type*} {l : Filter ι}
  {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} {B : Γ → Trajectory}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- All four assertions of Theorem 1.1 on the original space of the draws. -/
structure Forward (u : Pointers P U) (μ σ : ℝ) (hB : StandardBrownian Q B 1) : Prop where
  drift_pos : 0 < μ
  scale_pos : 0 < σ
  forward_weak : Tendsto (u.forwardPath μ σ) atTop (𝓝 (sqrtPathLaw hB))
  interpolated : Tendsto (u.interpolation μ σ) atTop (𝓝 (sqrtLaw hB))
  marginal : NormalLimit P (fun n ω => mainPath (history (U ω)) μ σ n 1)
  moments : MomentConvergence atTop P (fun n ω => mainPath (history (U ω)) μ σ n 1)
    Q (fun ω => B ω 1)
  strong : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => L (history (U ω)) n / Real.sqrt n) atTop (𝓝 μ)
  expectation : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |(∫ ω, L (history (U ω)) n ∂P) - μ*Real.sqrt n| ≤ C * (Real.log (n+2))^5
  variance_limit : Tendsto (fun n : ℕ =>
    variance (fun ω => L (history (U ω)) n) P / (σ^2*Real.sqrt n)) atTop (𝓝 1)
  internal : NormalLimit P (fun n ω => internalValue (history (U ω)) μ σ n)
  internal_moments : MomentConvergence atTop P
    (fun n ω => internalValue (history (U ω)) μ σ n) Q (fun ω => B ω 1)

/-- Theorem 1.2, with the inverse path law in the Borel J₁ topology. -/
structure Inverse (u : Pointers P U) (hb : 0 < b) (μ σ : ℝ)
    (hB : StandardBrownian Q B 1) : Prop where
  inverse_weak : Tendsto (u.inversePath hb μ σ) atTop (𝓝 (inversePathLaw hB))
  strong : ∀ᵐ ω ∂P, Tendsto (fun y =>
    (passage (history (U ω)) hb y : ℝ) / y^2) atTop (𝓝 (1/μ^2))
  moments : MomentConvergence atTop P
    (fun y ω => levelPath (history (U ω)) hb μ σ y 1) Q (fun ω => inverseLimit (B ω) 1)
  expectation : Tendsto (fun y : ℝ =>
    ((∫ ω, (passage (history (U ω)) hb y : ℝ) ∂P) - (y/μ)^2) /
      (y*Real.sqrt y)) atTop (𝓝 0)
  variance_limit : Tendsto (fun y : ℝ =>
    variance (fun ω => (passage (history (U ω)) hb y : ℝ)) P
      / (4*σ^2*y^3/μ^5)) atTop (𝓝 1)

theorem Pointers.forward (u : Pointers P U) {hB : StandardBrownian Q B 1}
    (hb : 0 < b) (h : ForwardLaw b μ σ hB) : Forward u μ σ hB := by
  refine ⟨h.drift_pos, h.scale_pos, ?_, ?_, u.normal h.marginal,
    u.moments (fun n => measurable_main_one b n μ σ) h.moments,
    u.preserves.quasiMeasurePreserving.ae h.strong, ?_, ?_, u.normal h.internal,
    u.moments (internalValue_measurable hb μ σ) h.internal_moments⟩
  · exact h.weak_J1.congr' (Eventually.of_forall fun n => (u.forwardPath_eq μ σ n).symm)
  · exact h.interpolated.congr' (Eventually.of_forall fun n => (u.interpolation_eq μ σ n).symm)
  · obtain ⟨C,hC,hc⟩ := h.expectation
    refine ⟨C,hC,fun n => ?_⟩
    have e : (∫ ω, L (history (U ω)) n ∂P) = ∫ ω, L (history ω) n ∂pointerLaw b :=
      (u.ident (measurable_L b n).aemeasurable).integral_eq
    rw [e]
    exact hc n
  · refine h.variance.congr' (Eventually.of_forall fun n => ?_)
    exact congrArg (· / (σ^2*Real.sqrt n))
      (u.ident (measurable_L b n).aemeasurable).variance_eq.symm

theorem Pointers.inverse (u : Pointers P U) {hb : 0 < b} (h : PassageLaw hb μ σ Q B) :
    Inverse u hb μ σ h.brownian := by
  have m (y : ℝ) : Measurable (fun ω : Sample b => (passage (history ω) hb y : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_passage hb y)
  refine ⟨h.weak_J1.congr' (Eventually.of_forall fun y => (u.inversePath_eq hb μ σ y).symm),
    u.preserves.quasiMeasurePreserving.ae h.strong,
    u.moments (fun y => measurable_level hb μ σ y 1) h.moments, ?_, ?_⟩
  · refine h.expectation.congr' (Eventually.of_forall fun y => ?_)
    exact congrArg (fun z => (z - (y/μ)^2)/(y*Real.sqrt y))
      (u.ident (m y).aemeasurable).integral_eq.symm
  · refine h.variance_limit.congr' (Eventually.of_forall fun y => ?_)
    exact congrArg (· / (4*σ^2*y^3/μ^5)) (u.ident (m y).aemeasurable).variance_eq.symm

theorem arbitrary_space (u : Pointers P U) {hb : 0 < b}
    {hB : StandardBrownian Q B 1} (h : FullLaw hb μ σ hB) :
    Forward u μ σ hB ∧ Inverse u hb μ σ h.passage.brownian :=
  ⟨u.forward hb h.forward, u.inverse h.passage⟩

universe w

/-- The same two constants work simultaneously for every branching number
and every realization of the independent, uniformly distributed pointers. -/
theorem universal :
    ∃ (S : Type) (_ : MeasurableSpace S) (R : Measure S) (_ : IsProbabilityMeasure R)
      (A : ℕ → S → Poisson.Cloud) (a v : ℝ),
      Poisson.Process R A volume ∧ Poisson.Rates R A a v ∧ 0 < a ∧ a < 1 ∧ 0 < v ∧
      ∀ b : ℕ, ∀ hb : 0 < b,
        drift b a = 2 * a * Real.sqrt b ∧ (volatility b v)^2 = 2 * v * Real.sqrt b ∧
        ∀ (Ω : Type w) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (U : Ω → Sample b) (u : Pointers P U),
          Forward u (drift b a) (volatility b v) Wiener.standard ∧
          Inverse u hb (drift b a) (volatility b v) Wiener.standard.double.restrict := by
  obtain ⟨S,mS,R,hR,A,a,v,hA,hr,ha,ha',hv,_,all⟩ :=
    logarithmic_invariance_and_first_passage
  refine ⟨S,mS,R,hR,A,a,v,hA,hr,ha,ha',hv,fun b hb => ?_⟩
  obtain ⟨d,s,h⟩ := all b hb
  exact ⟨d,s,fun _ _ _ _ _ u => arbitrary_space u h⟩

end
end FirstBatch.IV.Realization
