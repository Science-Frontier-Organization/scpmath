import Mathlib.MeasureTheory.Measure.Prod

/-! Gluing two probability spaces along a countable observation. The
construction only conditions on atoms, so there is no assumption about
regular conditional probabilities on either source space. -/

open MeasureTheory
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section

variable {Ω Γ α : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → α} {Y : Γ → α}

private lemma by_value (μ : Measure Ω) (mx : Measurable X)
    {s : Set Ω} (hs : MeasurableSet s) :
    (∑' a : α, μ (s ∩ X ⁻¹' {a})) = μ s := by
  have e : (⋃ a : α, s ∩ X ⁻¹' {a}) = s := by
    ext x
    simp
  have d : Pairwise (Function.onFun Disjoint (fun a : α => s ∩ X ⁻¹' {a})) := by
    intro i j h
    exact Set.disjoint_left.mpr fun x a b =>
      h ((show X x = i from a.2).symm.trans b.2)
  rw [←measure_iUnion d (fun a => hs.inter (mx (measurableSet_singleton a))),e]

private lemma unweight {a b : ℝ≥0∞} (ha : a ≠ ⊤) (h : b ≤ a) :
    a⁻¹ * (a * b) = b := by
  by_cases z : a = 0
  · rw [show b = 0 from bot_unique (h.trans_eq z),mul_zero,mul_zero]
  · exact ENNReal.inv_mul_cancel_left z ha

/-- Conditional independence within each common-value fibre gives
exact marginals, including when some of the fibres have measure zero. -/
theorem measure_glue (mx : Measurable X) (my : Measurable Y) (e : μ.map X = ν.map Y) :
    ∃ R : Measure (Ω × Γ), IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R μ ∧ MeasurePreserving Prod.snd R ν ∧
      ∀ᵐ z ∂R, X z.1 = Y z.2 := by
  have p (a : α) : μ (X ⁻¹' {a}) = ν (Y ⁻¹' {a}) := by
    rw [←Measure.map_apply mx (measurableSet_singleton a),e,
      Measure.map_apply my (measurableSet_singleton a)]
  let R : Measure (Ω × Γ) := Measure.sum fun a : α =>
    (μ (X ⁻¹' {a}))⁻¹ • ((μ.restrict (X ⁻¹' {a})).prod (ν.restrict (Y ⁻¹' {a})))
  have left : MeasurePreserving Prod.fst R μ := by
    refine ⟨measurable_fst,?_⟩
    ext s hs
    have b : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Γ) := by ext; simp
    rw [Measure.map_apply measurable_fst hs,b]
    unfold R
    rw [Measure.sum_apply_of_countable,←by_value μ mx hs]
    refine tsum_congr fun a => ?_
    rw [Measure.smul_apply,smul_eq_mul,Measure.prod_prod,Measure.restrict_apply hs,
      Measure.restrict_apply_univ,←p a,mul_comm (μ (s ∩ X ⁻¹' {a}))]
    exact unweight (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
  have right : MeasurePreserving Prod.snd R ν := by
    refine ⟨measurable_snd,?_⟩
    ext s hs
    have b : Prod.snd ⁻¹' s = (Set.univ : Set Ω) ×ˢ s := by ext; simp
    rw [Measure.map_apply measurable_snd hs,b]
    unfold R
    rw [Measure.sum_apply_of_countable,←by_value ν my hs]
    refine tsum_congr fun a => ?_
    rw [Measure.smul_apply,smul_eq_mul,Measure.prod_prod,Measure.restrict_apply hs,
      Measure.restrict_apply_univ,p a]
    exact unweight (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
  have prob : IsProbabilityMeasure R := by
    constructor
    have h := left.map_eq
    have g := congrArg (fun m : Measure Ω => m Set.univ) h
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using g
  refine ⟨R,prob,left,right,?_⟩
  unfold R
  apply Measure.ae_sum_iff.mpr
  intro a
  rw [Measure.prod_restrict]
  have h : ∀ᵐ z ∂(μ.prod ν).restrict ((X ⁻¹' {a}) ×ˢ (Y ⁻¹' {a})), X z.1 = Y z.2 := by
    filter_upwards [ae_restrict_mem ((mx (measurableSet_singleton a)).prod
      (my (measurableSet_singleton a)))] with z hz
    exact (show X z.1 = a from hz.1).trans (show Y z.2 = a from hz.2).symm
  rw [ae_iff,Measure.smul_apply,ae_iff.mp h,smul_zero]

#print axioms measure_glue
end
end FirstBatch.IV
