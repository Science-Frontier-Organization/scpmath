import FirstBatch.IV.PPPAddSeriesMark

/-! # Marked Mecke law. The integrand may see both the point and its cloud -/

namespace FirstBatch.IV.Poisson.AddOne.Series
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {E Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {D : Set Plane} {X : Ω → Cloud} {ν : Measure Plane}

def adjoin (z : E) (C : Finset E) : Finset E := insert z C

lemma adjoin_eq (z : Plane) (C : Cloud) : adjoin z C = insert z C := by
  unfold adjoin
  rw [Subsingleton.elim (fun a b : Plane => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq Plane)]

def marked (X : Ω → Cloud) (v : Plane × Ω) := (adjoin v.1 (X v.2),v.1)

omit [IsProbabilityMeasure P] in
lemma marked_measurable (h : Window P X ν (triangle N)) :
    Measurable[_,(space (triangle N)).prod inferInstance] (marked X) := by
  letI := space (triangle N)
  exact h.insert_measurable.prodMk measurable_fst

lemma marked_rectangle (h : Window P X ν (triangle N)) (mD : MeasurableSet D)
    (hD : D ⊆ triangle N) {U : Set Cloud} {B : Set Plane}
    (mU : MeasurableSet[space (triangle N)] U) (mB : MeasurableSet B) :
    ((ν.restrict D).prod P) ((marked X) ⁻¹' (U ×ˢ B)) =
      weighted P (count X (B ∩ D)) (X ⁻¹' U) := by
  letI := space (triangle N)
  haveI := h.restrict_finite hD
  let J := fun v : Plane × Ω => adjoin v.1 (X v.2)
  have mj : Measurable J := h.insert_measurable
  have he : (marked X) ⁻¹' (U ×ˢ B) = (J ⁻¹' U) ∩ (B ×ˢ Set.univ) := by
    ext v
    simp [J,marked]
  have hv : (weighted P (count X (B ∩ D))).map X =
      ((ν.restrict (B ∩ D)).prod P).map J :=
    h.mecke_measure (mB.inter mD) (Set.inter_subset_right.trans hD)
  rw [← Measure.map_apply h.map_measurable mU,hv,Measure.map_apply mj mU,
    ← Measure.restrict_restrict mB,Measure.restrict_prod_eq_prod_univ B,
    Measure.restrict_apply (mj mU),he]

omit [IsProbabilityMeasure P] in
lemma mark_rectangle_integral (h : Window P X ν (triangle N)) (D : Set Plane)
    {U : Set Cloud} {B : Set Plane} (mU : MeasurableSet[space (triangle N)] U) (mB : MeasurableSet B) :
    (∫⁻ ω, @mark Cloud (space (triangle N)) id D (X ω) (U ×ˢ B) ∂P) =
      weighted P (count X (B ∩ D)) (X ⁻¹' U) := by
  letI := space (triangle N)
  have he (ω : Ω) : mark (id : Cloud → Cloud) D (X ω) (U ×ˢ B) =
      (X ⁻¹' U).indicator (fun v => ENNReal.ofReal (count X (B ∩ D) v)) ω := by
    rw [mark_rectangle _ _ _ mU mB]
    by_cases hw : X ω ∈ U
    · rw [Set.indicator_of_mem hw,Set.indicator_of_mem (show ω ∈ X ⁻¹' U from hw),
        count,ENNReal.ofReal_natCast]
      rfl
    · rw [Set.indicator_of_not_mem hw,Set.indicator_of_not_mem (show ω ∉ X ⁻¹' U from hw)]
  simp_rw [he]
  rw [lintegral_indicator (h.map_measurable mU),weighted,
    withDensity_apply _ (h.map_measurable mU)]

theorem marked_mecke (h : Window P X ν (triangle N)) (mD : MeasurableSet D)
    (hD : D ⊆ triangle N) {f : Cloud × Plane → ℝ≥0∞}
    (mf : Measurable[(space (triangle N)).prod inferInstance] f) :
    (∫⁻ ω, ∑ z ∈ (X ω).filter (fun p => p ∈ D), f (X ω,z) ∂P) =
      ∫⁻ z in D, ∫⁻ ω, f (insert z (X ω),z) ∂P ∂ν := by
  letI := space (triangle N)
  haveI := h.restrict_finite hD
  let K := fun ω => mark (id : Cloud → Cloud) D (X ω)
  have mK : Measurable K :=
    (mark_measurable (N := N) measurable_id mD hD).comp h.map_measurable
  have mJ := marked_measurable h
  have he : ((ν.restrict D).prod P).map (marked X) = P.bind K := by
    refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => Set.univ)
      generateFrom_prod.symm isPiSystem_prod
      (Set.eq_univ_of_forall (fun _ => Set.mem_iUnion.mpr ⟨0,Set.mem_univ _⟩))
      (fun _ => ⟨Set.univ,show MeasurableSet (Set.univ : Set Cloud) from MeasurableSet.univ,
        Set.univ,show MeasurableSet (Set.univ : Set Plane) from MeasurableSet.univ,Set.univ_prod_univ⟩)
      (fun _ => measure_ne_top _ _) ?_
    rintro _ ⟨U,mU,B,mB,rfl⟩
    change MeasurableSet U at mU
    change MeasurableSet B at mB
    rw [Measure.map_apply mJ (mU.prod mB),Measure.bind_apply (mU.prod mB) mK.aemeasurable,
      marked_rectangle h mD hD mU mB]
    exact (mark_rectangle_integral h D mU mB).symm
  calc
    _ = ∫⁻ v, f v ∂P.bind K := by
      rw [Measure.lintegral_bind mK.aemeasurable mf.aemeasurable]
      exact lintegral_congr_ae (ae_of_all _ fun ω => (mark_lintegral id D (X ω) mf).symm)
    _ = ∫⁻ v, f (marked X v) ∂(ν.restrict D).prod P := by
      rw [← he,lintegral_map mf mJ]
    _ = _ := by
      rw [lintegral_prod (fun v => f (marked X v)) (mf.comp mJ).aemeasurable]
      simp only [marked,adjoin_eq]

end
end FirstBatch.IV.Poisson.AddOne.Series
