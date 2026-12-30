import FirstBatch.IV.OccupancyTiles

open MeasureTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {M N : ℕ}

lemma raster_subset (M N : ℕ) (S : Cloud) : raster M N S ⊆ window 0 (N*M) :=
  inter_subset_right

namespace Process

omit [IsProbabilityMeasure P] in
lemma raster_absent (h : Process P A ρ) (hM : 0 < M) (N : ℕ) (e : Edge) :
    MeasurableSet {ω | e ∉ raster M N (A N ω)} := by
  by_cases b : e ∈ window 0 (N*M)
  · have k : ({e} : Config) ⊆ window 0 (N*M) := singleton_subset_iff.mpr b
    have eq : {ω | e ∉ raster M N (A N ω)} =
        {ω | avoids (A N ω) (region M {e})} := by
      ext ω
      rw [Set.mem_setOf_eq,Set.mem_setOf_eq,←raster_empty_iff hM _ k]
      by_cases z : e ∈ raster M N (A N ω)
      · have g := nonempty_iff_ne_empty.mp
          (show (raster M N (A N ω) ∩ {e}).Nonempty from ⟨e,mem_inter.mpr ⟨z,by simp⟩⟩)
        exact iff_of_false (not_not.mpr z) g
      · refine iff_of_true z ?_
        by_contra g
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr g
        obtain ⟨r,t⟩ := mem_inter.mp hi
        exact z ((mem_singleton.mp t) ▸ r)
    rw [eq]
    exact h.measurable _ _ (region_measurable ..) (region_subset hM k)
  · have e : {ω | e ∉ raster M N (A N ω)} = Set.univ :=
      Set.eq_univ_of_forall fun _ t => b (raster_subset _ _ _ t)
    rw [e]; exact MeasurableSet.univ

omit [IsProbabilityMeasure P] in
theorem raster_measurable (h : Process P A ρ) (hM : 0 < M) (N : ℕ) :
    Measurable (fun ω => raster M N (A N ω)) := by
  apply measurable_to_countable'
  intro S
  have g : (fun ω => raster M N (A N ω)) ⁻¹' {S} =
      ⋂ e : Edge, {ω | e ∈ raster M N (A N ω) ↔ e ∈ S} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq,
      Finset.ext_iff]
  rw [g]
  apply MeasurableSet.iInter
  intro e
  by_cases k : e ∈ S
  · simpa [k,Set.compl_setOf] using (h.raster_absent hM N e).compl
  · simpa [k] using h.raster_absent hM N e

end Process

end
end FirstBatch.IV.Poisson
