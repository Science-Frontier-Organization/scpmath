import FirstBatch.V.AfterRisk

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval Classical ENNReal
namespace Retry.After


/-! The argument works for the stronger lower-bound experiment of §8.1.
All propensities can be supplied in advance and the budget need only
hold in expectation. The future of the success tape is still hidden. -/

structure Oracle (f : Space → ℝ) where
  effort : Space → ℕ → ℕ
  meas : ∀ i, Measurable fun w => effort w i
  output : Measurable f
  stable : ∀ w v, (∀ i, (v i).1.1.1 = (w i).1.1.1) → agrees w v (effort w) →
    effort v = effort w ∧ f v = f w

variable {f : Space → ℝ} {ν : Measure I} {B δ r : ℝ}

namespace Oracle

variable (a : Oracle f)

def allowed (ν : Measure I) (B : ℝ) :=
  ∀ (P : Measure Latent) [IsProbabilityMeasure P], propensities P = ν →
    ∃ u : Space → ℝ, Integrable u (law P) ∧ (∫ w, u w ∂law P) ≤ B ∧
      ∀ᵐ w ∂law P, ∀ s : Finset ℕ, (∑ i ∈ s, (a.effort w i:ℝ)) ≤ u w

def simulate : Policy (f ∘ expand) where
  effort w := a.effort (expand w)
  meas i := (a.meas i).comp expand_meas
  output := a.output.comp expand_meas
  stable w v q s m := a.stable (expand w) (expand v) q (expanded_agree q s m)

theorem works (h : a.allowed ν B) : a.simulate.Works ν B := by
  intro P _ e
  obtain ⟨u,hu,c,b⟩ := h P e
  have v := expand_law P
  refine ⟨u ∘ expand,(v.integrable_comp hu.aestronglyMeasurable).mpr hu,?_,?_⟩
  · have m : AEStronglyMeasurable u ((experiment geoKernel P).map expand) := by
      rw [v.map_eq]
      exact hu.aestronglyMeasurable
    simp only [Function.comp_apply]
    rw [←integral_map v.measurable.aemeasurable m,v.map_eq]
    exact c
  · exact v.quasiMeasurePreserving.ae b

variable [IsProbabilityMeasure ν]

theorem rms_lower (hb : 0 < B) (hr : 0 ≤ r) (h : a.allowed ν B) (u : uniformRMS ν f r) :
    retryRate B ν/32 ≤ √10*r :=
  a.simulate.eq812 hb hr (a.works h)
    (fun P _ e => quadratic_push (expand_law P) a.output (u P e))

theorem hp_lower (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10)
    (h : a.allowed ν B) (u : uniformHP ν f r δ) :
    retryRate (B/confidenceLog δ) ν/32 ≤ r :=
  a.simulate.eq811 hb hd hs (a.works h)
    (fun P _ e => within_push (expand_law P) a.output (u P e))

#print axioms rms_lower
#print axioms hp_lower
end Oracle

theorem eq813 (ν : Measure I) [IsProbabilityMeasure ν] (hb : 0 < B) :
    rate B (geoMix ν)/128 ≤ rootRisk ν B ∧ rootRisk ν B ≤ 12*√2*rate B (geoMix ν) := by
  have r := theorem81 ν hb (δ:=1/10) (by norm_num) le_rfl
  have e := geo_comparison ν hb
  refine ⟨(div_le_div_of_nonneg_right e.2 (by norm_num)).trans r.1,r.2.1.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left e.1 (show 0 ≤ 12*√2 by positivity)
  convert h using 1
  field_simp
  ring

#print axioms eq813

end Retry.After

end
end FirstBatch.V
