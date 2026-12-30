import FirstBatch.V.Signals
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

variable {β : Type*} [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]

theorem Test.inner {κ : Kernel α β} [IsMarkovKernel κ] {f : α × β → ℝ}
    (t : Test f) : Test (fun a => ∫ b, f (a,b) ∂κ a) := by
  obtain ⟨c,h⟩ := t.bound
  refine ⟨(t.meas.stronglyMeasurable.integral_kernel_prod_right').measurable,
    c,fun a => ?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have i := (t.comp (show Measurable (fun b : β => (a,b)) from measurable_const.prodMk measurable_id)).int (κ a)
  simpa using integral_mono i.norm (integrable_const c) (fun b =>
    (Real.norm_eq_abs _).le.trans (h (a,b)))

/-- A conditionally independent observation whose kernel is unchanged
by the two hypotheses contributes zero log likelihood. -/
def Tilt.attach (d : Tilt μ) (κ : Kernel α β) [IsMarkovKernel κ]
    (same : ∀ a, κ (d.τ a) = κ a) :
    Tilt (μ ⊗ₘ κ) where
  τ x := (d.τ x.1,x.2)
  measurable := (d.measurable.comp measurable_fst).prodMk measurable_snd
  involutive x := by simp [d.involutive _]
  L := fun x => d.L x.1
  K := fun x => d.K x.1
  testL := d.testL.comp measurable_fst
  testK := d.testK.comp measurable_fst
  change f t := by
    have a := ((d.testL.comp (measurable_fst : Measurable (Prod.fst : α × β → α))).neg.exponential.mul t)
    have b := t.comp ((d.measurable.comp measurable_fst).prodMk measurable_snd)
    erw [Measure.integral_compProd (a.int _),Measure.integral_compProd (b.int _)]
    simpa only [integral_const_mul,same,Function.comp_apply] using d.change _ (t.inner (κ:=κ))
  center f t h := by
    have a := t.mul (d.testL.comp measurable_fst)
    have b := t.mul (d.testK.comp measurable_fst)
    erw [Measure.integral_compProd (a.int _),Measure.integral_compProd (b.int _)]
    have e (x : α) : (∫ y, f (d.τ x,y) ∂κ (d.τ x)) = ∫ y, f (x,y) ∂κ x := by
      rw [same]
      exact integral_congr_ae (Eventually.of_forall fun y => h (x,y))
    simpa only [integral_mul_const] using d.center _ (t.inner (κ:=κ)) e

theorem eq_of_tests {ν : Measure α} [IsProbabilityMeasure ν]
    (e : ∀ f, Test f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  ext s hs
  have h := e _ (Test.prob hs)
  rw [integral_indicator_const _ hs,integral_indicator_const _ hs] at h
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa [Measure.real] using h

theorem map_compProd_left {ν : Measure α} [IsProbabilityMeasure ν] (κ : Kernel α β)
    [IsMarkovKernel κ] {τ : α → α} (h : MeasurePreserving τ μ ν)
    (same : ∀ x, κ (τ x) = κ x) :
    MeasurePreserving (Prod.map τ id) (μ ⊗ₘ κ) (ν ⊗ₘ κ) := by
  have m : Measurable (Prod.map τ (id : β → β)) := h.measurable.prodMap measurable_id
  refine ⟨m,?_⟩
  letI : IsProbabilityMeasure ((μ ⊗ₘ κ).map (Prod.map τ id)) :=
    ⟨by rw [Measure.map_apply m MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply eq_of_tests
  intro f t
  rw [integral_map m.aemeasurable t.meas.aestronglyMeasurable,
    Measure.integral_compProd ((t.comp m).int _),Measure.integral_compProd (t.int _)]
  simpa only [same,Prod.map_apply,id] using pull h (t.inner (κ:=κ)).meas

end
end FirstBatch.V
