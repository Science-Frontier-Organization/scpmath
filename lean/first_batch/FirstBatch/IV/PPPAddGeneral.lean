import FirstBatch.IV.PPPAddTests

/-! # Appendix A.3 on an arbitrary measurable space

There is no finite-total-intensity or simplicity hypothesis here. We
observe the process through its counts on measurable sets of finite
intensity. Insertion adds one to all tests containing the given point,
including for intensity measures with atoms. -/

namespace FirstBatch.IV.Poisson.AddOne.General
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical ENNReal
noncomputable section

universe u
variable {E : Type u} {Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} {X : Ω → Record ν}

theorem Counts.project (h : Counts P ν X) (B : Test ν) (I : Finset (Test ν)) :
    ((bias P X B).map X).map I.restrict =
      (((ν.restrict B.val).prod P).map (insertPoint X)).map I.restrict := by
  let F : Option I → Test ν := fun i => Option.elim i B Subtype.val
  let f := fun (x : Option I → ℕ) (i : I) => x (some i)
  have hm := measurable_of_countable f
  have hi := h.test_law F none
  have hI : Measurable (coordinates (insertPoint X) F) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply (F j)).comp h.insert_measurable
  have hh := congrArg (fun μ => Measure.map f μ) hi
  dsimp only at hh
  rw [Measure.map_map hm (h.coordinates_measurable F),Measure.map_map hm hI] at hh
  rw [Measure.map_map I.measurable_restrict h.measurable,
    Measure.map_map I.measurable_restrict h.insert_measurable]
  exact hh

/-- Size-biased law on the entire process, not just a fixed finite list. -/
theorem Counts.mecke_measure (h : Counts P ν X) (B : Test ν) :
    (bias P X B).map X = ((ν.restrict B.val).prod P).map (insertPoint X) := by
  haveI := h.bias_finite B
  let Q := fun I : Finset (Test ν) => ((bias P X B).map X).map I.restrict
  have h₁ : IsProjectiveLimit ((bias P X B).map X) Q := fun _ => rfl
  exact h₁.unique (fun I => (h.project B I).symm)

/-- Equation (A.4) for every nonnegative, count-measurable functional. -/
theorem Counts.mecke_lintegral (h : Counts P ν X) (B : Test ν)
    {H : Record ν → ℝ≥0∞} (mH : Measurable H) :
    (∫⁻ ω, (X ω B:ℝ≥0∞) * H (X ω) ∂P) =
      ∫⁻ z in B.val, ∫⁻ ω, H (insertPoint X (z,ω)) ∂P ∂ν := by
  have mm := ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (h.count_measurable B))
  calc
    _ = ∫⁻ ω, H (X ω) ∂bias P X B := by
      have he := lintegral_withDensity_eq_lintegral_mul P mm.ennreal_ofReal (mH.comp h.measurable)
      simpa only [bias,weighted,Function.comp_apply,ENNReal.ofReal_natCast] using he.symm
    _ = ∫⁻ v : E × Ω, H (insertPoint X v) ∂(ν.restrict B.val).prod P := by
      rw [← lintegral_map mH h.measurable,h.mecke_measure B,lintegral_map mH h.insert_measurable]
    _ = _ := lintegral_prod _ (mH.comp h.insert_measurable).aemeasurable

omit [IsProbabilityMeasure P] in
lemma Counts.count_real (h : Counts P ν X) (B : Test ν) : Measurable (fun ω => (X ω B:ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (h.count_measurable B)

lemma test_finite (B : Test ν) : IsFiniteMeasure (ν.restrict B.val) where
  measure_univ_lt_top := by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr B.prop.2

theorem Counts.mecke_integrable_iff (h : Counts P ν X) (B : Test ν)
    {H : Record ν → ℝ} (mH : Measurable H) :
    Integrable (fun ω => (X ω B:ℝ) * H (X ω)) P ↔
    Integrable (fun v : E × Ω => H (insertPoint X v)) ((ν.restrict B.val).prod P) := by
  have m₁ := h.measurable.aemeasurable (μ := bias P X B)
  have m₂ := h.insert_measurable.aemeasurable (μ := (ν.restrict B.val).prod P)
  change _ ↔ Integrable (H ∘ insertPoint X) _
  rw [← integrable_map_measure mH.aestronglyMeasurable m₂,← h.mecke_measure B,
    integrable_map_measure mH.aestronglyMeasurable m₁,bias,
    weighted_integrable (h.count_real B) (fun _ => Nat.cast_nonneg _)]
  rfl

theorem Counts.mecke_integral (h : Counts P ν X) (B : Test ν)
    {H : Record ν → ℝ} (mH : Measurable H)
    (hi : Integrable (fun ω => (X ω B:ℝ) * H (X ω)) P) :
    (∫ ω, (X ω B:ℝ) * H (X ω) ∂P) =
      ∫ z in B.val, ∫ ω, H (insertPoint X (z,ω)) ∂P ∂ν := by
  haveI := test_finite B
  have m₁ := h.measurable.aemeasurable (μ := bias P X B)
  have m₂ := h.insert_measurable.aemeasurable (μ := (ν.restrict B.val).prod P)
  calc
    _ = ∫ ω, H (X ω) ∂bias P X B :=
      (weighted_integral (h.count_real B) (fun _ => Nat.cast_nonneg _) _).symm
    _ = ∫ v : E × Ω, H (insertPoint X v) ∂(ν.restrict B.val).prod P := by
      rw [← integral_map m₁ mH.aestronglyMeasurable,h.mecke_measure B,
        integral_map m₂ mH.aestronglyMeasurable]
    _ = _ := integral_prod _ ((h.mecke_integrable_iff B mH).mp hi)

/-- Signed equation (A.3). The two moment conditions suffice on every
measurable space, including for intensities with atoms. -/
theorem Counts.covariance (h : Counts P ν X) (B : Test ν)
    {H : Record ν → ℝ} (mH : Measurable H)
    (hH : Integrable (fun ω => H (X ω)) P)
    (hi : Integrable (fun ω => (X ω B:ℝ) * H (X ω)) P) :
    Integrable (fun z => ∫ ω, H (insertPoint X (z,ω)) - H (X ω) ∂P) (ν.restrict B.val) ∧
    (∫ ω, H (X ω) * X ω B ∂P) - (∫ ω, H (X ω) ∂P) * (∫ ω, (X ω B:ℝ) ∂P) =
      ∫ z in B.val, ∫ ω, H (insertPoint X (z,ω)) - H (X ω) ∂P ∂ν := by
  haveI := test_finite B
  have hf := (h.mecke_integrable_iff B mH).mp hi
  have he : (fun z => ∫ ω, H (insertPoint X (z,ω)) - H (X ω) ∂P) =ᵐ[ν.restrict B.val]
      fun z => (∫ ω, H (insertPoint X (z,ω)) ∂P) - (∫ ω, H (X ω) ∂P) := by
    filter_upwards [hf.prod_right_ae] with z hz
    exact integral_sub hz hH
  refine ⟨(hf.integral_prod_left.sub (integrable_const _)).congr he.symm,?_⟩
  simp_rw [mul_comm (H (X _) : ℝ)]
  rw [integral_congr_ae he,integral_sub hf.integral_prod_left (integrable_const _),
    h.mecke_integral B mH hi,setIntegral_const,smul_eq_mul,(h.first_moment B).2,mul_comm]

end
end FirstBatch.IV.Poisson.AddOne.General
