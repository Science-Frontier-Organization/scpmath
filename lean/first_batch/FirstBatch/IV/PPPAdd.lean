import FirstBatch.IV.PPPAddBias

/-! # Appendix A.3: the Mecke and covariance identities

The extended nonnegative integral formula has no moment assumptions.
In the signed formula the functional and its product with the count
are integrable; insertion integrability is a conclusion. -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Finset E}
    {ν : Measure E} {W D : Set E}

/-- Equation (A.4) without finiteness assumptions on either integral. -/
theorem Window.mecke_lintegral (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W)
    {H : Finset E → ℝ≥0∞} (mH : Measurable[space W] H) :
    (∫⁻ ω, ENNReal.ofReal (count X D ω) * H (X ω) ∂P) =
      ∫⁻ z in D, ∫⁻ ω, H (insert z (X ω)) ∂P ∂ν := by
  letI := space W
  have h₁ := h.map_measurable
  have h₂ := h.insert_measurable
  calc
    _ = ∫⁻ ω, H (X ω) ∂weighted P (count X D) :=
      (lintegral_withDensity_eq_lintegral_mul P (h.count_measurable mD hD).ennreal_ofReal
        (mH.comp h₁)).symm
    _ = ∫⁻ v : E × Ω, H (insert v.1 (X v.2)) ∂(ν.restrict D).prod P := by
      rw [← lintegral_map mH h₁,h.mecke_measure mD hD,lintegral_map mH h₂]
    _ = _ := lintegral_prod _ (mH.comp h₂).aemeasurable

omit [IsProbabilityMeasure P] in
lemma Window.restrict_finite (h : Window P X ν W) (hD : D ⊆ W) :
    IsFiniteMeasure (ν.restrict D) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (h.sub_finite hD)

theorem Window.mecke_integral (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W)
    {H : Finset E → ℝ} (mH : Measurable[space W] H)
    (hi : Integrable (fun ω => count X D ω * H (X ω)) P) :
    Integrable (fun v : E × Ω => H (insert v.1 (X v.2))) ((ν.restrict D).prod P) ∧
    (∫ ω, count X D ω * H (X ω) ∂P) =
      ∫ z in D, ∫ ω, H (insert z (X ω)) ∂P ∂ν := by
  letI := space W
  haveI := h.restrict_finite hD
  have h₁ := h.map_measurable.aemeasurable (μ := weighted P (count X D))
  have h₂ := h.insert_measurable.aemeasurable (μ := (ν.restrict D).prod P)
  have hm : Integrable H ((weighted P (count X D)).map X) := by
    rw [integrable_map_measure mH.aestronglyMeasurable h₁,
      weighted_integrable (h.count_measurable mD hD) (count_nonneg _ _)]
    exact hi
  rw [h.mecke_measure mD hD] at hm
  have hf := (integrable_map_measure mH.aestronglyMeasurable h₂).mp hm
  refine ⟨hf,?_⟩
  calc
    _ = ∫ ω, H (X ω) ∂weighted P (count X D) :=
        (weighted_integral (h.count_measurable mD hD) (count_nonneg _ _) _).symm
    _ = ∫ v : E × Ω, H (insert v.1 (X v.2)) ∂(ν.restrict D).prod P := by
      rw [← integral_map h₁ mH.aestronglyMeasurable,h.mecke_measure mD hD,
        integral_map h₂ mH.aestronglyMeasurable]
    _ = _ := integral_prod _ hf

/-- Equation (A.3), with covariance written as E[MH] − E[M]E[H]. -/
theorem Window.covariance (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W)
    {H : Finset E → ℝ} (mH : Measurable[space W] H)
    (hH : Integrable (fun ω => H (X ω)) P)
    (hi : Integrable (fun ω => count X D ω * H (X ω)) P) :
    Integrable (fun z => ∫ ω, H (insert z (X ω)) - H (X ω) ∂P) (ν.restrict D) ∧
    (∫ ω, count X D ω * H (X ω) ∂P) - (∫ ω, count X D ω ∂P) * (∫ ω, H (X ω) ∂P) =
      ∫ z in D, ∫ ω, H (insert z (X ω)) - H (X ω) ∂P ∂ν := by
  haveI := h.restrict_finite hD
  obtain ⟨hf,he⟩ := h.mecke_integral mD hD mH hi
  have he' : (fun z => ∫ ω, H (insert z (X ω)) - H (X ω) ∂P) =ᵐ[ν.restrict D]
      fun z => (∫ ω, H (insert z (X ω)) ∂P) - (∫ ω, H (X ω) ∂P) := by
    filter_upwards [hf.prod_right_ae] with z hz
    exact integral_sub hz hH
  refine ⟨(hf.integral_prod_left.sub (integrable_const _)).congr he'.symm,?_⟩
  rw [integral_congr_ae he',integral_sub hf.integral_prod_left (integrable_const _),
    he,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  exact congrArg (fun x => (∫ z in D, ∫ ω, H (insert z (X ω)) ∂P ∂ν) -
    x * (∫ ω, H (X ω) ∂P)) (h.first_moment mD hD).2

end
end FirstBatch.IV.Poisson.AddOne
