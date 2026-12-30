import FirstBatch.IV.Pixel

open MeasureTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

/-- Half-open cells assign a shared boundary to at most one cell. -/
def strip (M i : ℕ) := Set.Ico ((i:ℝ)/M) (((i:ℝ)+1)/M)
def tile (M : ℕ) (e : Edge) : Set Plane := strip M e.1 ×ˢ strip M e.2
def region (M : ℕ) (T : Config) := ⋃ e ∈ T, tile M e
def occupancy (ρ : Measure Plane) (M : ℕ) : Chances Edge :=
  occupiedProb ∘ (fun e => ρ.real (tile M e))

variable {M N : ℕ} {p : Plane} {e : Edge} {T : Config}

lemma tile_measurable (M : ℕ) (e : Edge) : MeasurableSet (tile M e) :=
  measurableSet_Ico.prod measurableSet_Ico
lemma region_measurable (M : ℕ) (T : Config) : MeasurableSet (region M T) :=
  T.measurableSet_biUnion fun e _ => tile_measurable M e

lemma strip_iff (hM : 0 < M) (i : ℕ) (x : ℝ) :
    x ∈ strip M i ↔ 0 ≤ x ∧ ⌊(M:ℝ)*x⌋₊ = i := by
  have m : 0 < (M:ℝ) := by positivity
  rw [strip,Set.mem_Ico,div_le_iff₀ m,lt_div_iff₀ m,mul_comm x]
  constructor
  · intro h
    have b : 0 ≤ (M:ℝ)*x := (Nat.cast_nonneg _).trans h.1
    exact ⟨nonneg_of_mul_nonneg_right b m,(Nat.floor_eq_iff b).mpr h⟩
  · rintro ⟨a,b⟩
    exact (Nat.floor_eq_iff (mul_nonneg m.le a)).mp b

lemma pixel_of_tile (hM : 0 < M) (h : p ∈ tile M e) : pixel M p = e :=
  Prod.ext ((strip_iff hM e.1 p.1).mp h.1).2 ((strip_iff hM e.2 p.2).mp h.2).2

lemma tile_of_pixel (hM : 0 < M) (h : p ∈ triangle N) : p ∈ tile M (pixel M p) :=
  ⟨(strip_iff hM _ _).mpr ⟨h.1,rfl⟩,
    (strip_iff hM _ _).mpr ⟨h.1.trans h.2.1.le,rfl⟩⟩

lemma tile_subset (hM : 0 < M) (h : e ∈ window 0 (N*M)) : tile M e ⊆ triangle N := by
  intro p hp
  have m : 0 < (M:ℝ) := by positivity
  obtain ⟨_,a,b⟩ := mem_window.mp h
  have u : (e.1:ℝ)+1 ≤ e.2 := by exact_mod_cast a
  have v : (e.2:ℝ)+1 ≤ (N:ℝ)*M := by exact_mod_cast b
  refine ⟨(strip_iff hM _ _ |>.mp hp.1).1,?_,?_⟩
  · exact hp.1.2.trans_le ((div_le_div_of_nonneg_right u m.le).trans hp.2.1)
  · exact hp.2.2.trans_le ((div_le_iff₀ m).mpr v)

lemma region_subset (hM : 0 < M) (hT : T ⊆ window 0 (N*M)) : region M T ⊆ triangle N := by
  intro p hp
  obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp hp
  exact tile_subset hM (hT hi) hi'

lemma disjoint_tiles (hM : 0 < M) (T : Config) : (↑T : Set Edge).PairwiseDisjoint (tile M) :=
  fun _ _ _ _ g => Set.disjoint_left.mpr fun _ h k =>
    g ((pixel_of_tile hM h).symm.trans (pixel_of_tile hM k))

lemma tile_volume (hM : 0 < M) (e : Edge) :
    volume (tile M e) = ENNReal.ofReal (1/(M:ℝ)^2) := by
  change (volume.prod volume) (strip M e.1 ×ˢ strip M e.2) = _
  rw [Measure.prod_prod,strip,strip,Real.volume_Ico,Real.volume_Ico,
      ←sub_div,←sub_div,add_sub_cancel_left,add_sub_cancel_left,
      ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma occupancy_volume (hM : 0 < M) : occupancy volume M = base M := by
  funext i
  simp only [occupancy,Function.comp_apply,Measure.real,tile_volume hM,base,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(M:ℝ)^2)]

lemma raster_empty_iff (hM : 0 < M) (S : Cloud) (hT : T ⊆ window 0 (N*M)) :
    raster M N S ∩ T = ∅ ↔ avoids S (region M T) := by
  constructor
  · intro h p hp g
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp g
    have e : i ∈ raster M N S :=
      mem_inter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,tile_subset hM (hT hi) hi'⟩,
        pixel_of_tile hM hi'⟩,hT hi⟩
    exact (nonempty_iff_ne_empty.mp ⟨i,mem_inter.mpr ⟨e,hi⟩⟩) h
  · intro h
    by_contra a
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr a
    obtain ⟨a,b⟩ := mem_inter.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_inter.mp a).1
    obtain ⟨q,g⟩ := mem_filter.mp hp
    exact h p q (Set.mem_iUnion₂.mpr ⟨_,b,tile_of_pixel hM g⟩)

end
end FirstBatch.IV.Poisson
