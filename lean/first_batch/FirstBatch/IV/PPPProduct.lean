import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! # Finite tests on independent countable coordinates -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

variable {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma measurable_choice [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {g : α → ι} (hg : Measurable g) (f : ι → α → β) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (g x) x) := by
  intro s hs
  have he : (fun x => f (g x) x) ⁻¹' s = ⋃ i, g ⁻¹' {i} ∩ f i ⁻¹' s := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i => (hg (measurableSet_singleton _)).inter (hf i hs)

variable (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

lemma projection (i : ι) : MeasurePreserving (fun ω : ι → α => ω i)
    (Measure.infinitePi μ) (μ i) := by
  refine ⟨measurable_pi_apply i,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have h := Measure.infinitePi_pi μ (s := {i}) (t := fun _ => s) (fun _ _ => hs)
  have e : Set.pi (↑({i} : Finset ι)) (fun _ => s) = (fun ω : ι → α => ω i) ⁻¹' s := by
    ext ω
    simp [Set.pi]
  simpa [e] using h

lemma projections_indep :
    iIndepFun (fun (i : ι) (ω : ι → α) => ω i) (Measure.infinitePi μ) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t ht
  have h : (⋂ i ∈ s, (fun ω : ι → α => ω i) ⁻¹' t i) = Set.pi (↑s) t := by
    ext ω
    simp [Set.pi]
  rw [h,Measure.infinitePi_pi μ ht]
  apply prod_congr rfl
  intro i hi
  rw [← Measure.map_apply (measurable_pi_apply _) (ht i hi),(projection μ i).map_eq]

lemma projection_pair {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun ω : ι → α => (ω i,ω j))
      (Measure.infinitePi μ) ((μ i).prod (μ j)) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),?_⟩
  have h := (indepFun_iff_map_prod_eq_prod_map_map (projection μ i).measurable.aemeasurable
    (projection μ j).measurable.aemeasurable).mp ((projections_indep μ).indepFun hij)
  rw [(projection μ i).map_eq,(projection μ j).map_eq] at h
  exact h

lemma product_mean (s : Finset ι) (f : ι → α → ℂ) (mf : ∀ i, Measurable (f i)) :
    (∫ ω, ∏ i ∈ s, f i (ω i) ∂Measure.infinitePi μ) = ∏ i ∈ s, ∫ x, f i x ∂μ i := by
  let g : (s → α) → ℂ := fun x => ∏ i : s, f i (x i)
  have mg : Measurable g := by
    unfold g
    exact Finset.measurable_prod _ (fun i _ => (mf i).comp (measurable_pi_apply i))
  have he (ω : ι → α) : (∏ i ∈ s, f i (ω i)) = g (s.restrict ω) :=
    Finset.prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl) _
  simp_rw [he]
  rw [integral_restrict_infinitePi _ mg.aestronglyMeasurable,
    Finset.prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  exact @integral_fintype_prod_eq_prod ℂ _ s _ (fun _ => α) (fun i => f i)
    (fun i => MeasureSpace.mk (μ i)) (fun i => inferInstanceAs (SigmaFinite (μ i)))

end
end FirstBatch.IV.Poisson.PPP
