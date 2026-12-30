import FirstBatch.IV.PPPAdd

/-! # The packing functional is measurable on the configuration space

On every finite cloud, including those with ties, sufficiently fine pixels
recover both the labels and the non-strict endpoint comparison. -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Observation Finset Filter Topology
open scoped Classical
noncomputable section

def H (s t : ℝ) (C : Cloud) : ℝ := logPacks pairwiseFit (windowPoints s t C)

def ordered (e f : Grid.Edge) : Prop := e.2 ≤ f.1 ∨ f.2 ≤ e.1

variable {N : ℕ} {D : Set Plane} {s t : ℝ}

lemma occupied_data (M : ℕ) (mD : MeasurableSet D) (hD : D ⊆ triangle N) :
    Measurable[Observation.space N] (occupied N M D) := by
  letI := Observation.space N
  have hm (e : Grid.Edge) : MeasurableSet {C | e ∈ occupied N M D C} := by
    by_cases he : e ∈ boxes N M
    · have hz := mD.inter ((pixel_measurable M) (measurableSet_singleton e))
      simpa [occupied,he,Set.compl_setOf,zone] using
        (absent_measurable hz (Set.inter_subset_left.trans hD)).compl
    · simp [occupied,he]
  apply measurable_to_countable'
  intro S
  have he : occupied N M D ⁻¹' {S} =
      ⋂ e : Grid.Edge, {C | e ∈ occupied N M D C ↔ e ∈ S} := by
    ext C
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq,
      Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro e
  by_cases k : e ∈ S
  · simpa [k] using hm e
  · simpa [k,Set.compl_setOf] using (hm e).compl

lemma occupied_eq (M : ℕ) (hD : D ⊆ triangle N) (C : Cloud) :
    occupied N M D C = (C.filter fun p => p ∈ D).image (pixel M) := by
  ext e
  rw [occupied,mem_filter,mem_image]
  constructor
  · rintro ⟨_,hne⟩
    by_contra h
    apply hne
    intro p hp hz
    exact h ⟨p,mem_filter.mpr ⟨hp,hz.1⟩,hz.2⟩
  · rintro ⟨p,hp,rfl⟩
    have hv := mem_filter.mp hp
    exact ⟨in_boxes M (hD hv.2),fun hx => hx p hv.1 ⟨hv.2,rfl⟩⟩

lemma eventually_le {x y : ℝ} (hy : 0 ≤ y) :
    ∀ᶠ M in atTop, x ≤ y ↔ atCell M x ≤ atCell M y := by
  by_cases h : x ≤ y
  · exact Eventually.of_forall fun M => iff_of_true h (cell_mono M h)
  exact (eventually_cell_lt hy (not_le.mp h)).mono fun _ h' => iff_of_false h (not_le.mpr h')

lemma occupied_log (hD : D ⊆ triangle N) (C : Cloud) :
    ∀ᶠ M in atTop, logPacks ordered (occupied N M D C) =
      logPacks pairwiseFit (C.filter fun p => p ∈ D) := by
  let S := C.filter fun p => p ∈ D
  have hp (p) (h : p ∈ S) := hD (mem_filter.mp h).2
  have h₁ : ∀ᶠ M in atTop, ∀ p ∈ S, ∀ q ∈ S,
      (pixel M p = pixel M q → p = q) ∧
        (pairwiseFit p q ↔ ordered (pixel M p) (pixel M q)) := by
    rw [eventually_all_finset]
    intro p h
    rw [eventually_all_finset]
    intro q h'
    exact (separate_pixels (hp p h) (hp q h')).and
      (((eventually_le (x := p.2) (hp q h').1).and
        (eventually_le (x := q.2) (hp p h).1)).mono fun _ g => or_congr g.1 g.2)
  filter_upwards [h₁] with M h
  rw [occupied_eq M hD,logPacks,logPacks]
  exact congrArg (fun n : ℕ => Real.log (n:ℝ)) (countPacks_image
    (e := pixel M) (A := S) (fun p h₁ q h₂ => (h p h₁ q h₂).1)
    (fun p h₁ q h₂ _ => (h p h₁ q h₂).2)).symm

theorem H_measurable (hs : 0 ≤ s) (ht : t < N) :
    Measurable[space (triangle N)] (H s t) := by
  letI := Observation.space N
  have hD := wedge_subset hs ht
  have hm (M : ℕ) : Measurable (fun C => logPacks ordered (occupied N M (wedge s t) C)) :=
    (measurable_of_countable (logPacks ordered)).comp
      (occupied_data M (wedge_measurable s t) hD)
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro C
  apply tendsto_const_nhds.congr'
  filter_upwards [occupied_log hD C] with M h
  have he : (C.filter fun p => p ∈ wedge s t) = windowPoints s t C := by
    ext p
    simp [windowPoints,wedge]
  rw [he] at h
  exact h.symm

end
end FirstBatch.IV.Poisson.AddOne
