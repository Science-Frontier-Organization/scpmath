import FirstBatch.IV.OccupancyTiles

open MeasureTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {M N : ℕ}

lemma tile_upper (hr : Intensity ρ) (hM : 0 < M) (e : Edge) :
    ρ (tile M e) ≤ ENNReal.ofReal (2/(M:ℝ)^2) := by
  have h := hr.2 (tile M e)
  rw [two_smul,Measure.add_apply,tile_volume hM,←ENNReal.ofReal_add (by positivity) (by positivity),
    ←add_div,one_add_one_eq_two] at h
  exact h

lemma tile_finite (hr : Intensity ρ) (hM : 0 < M) (e : Edge) : ρ (tile M e) ≠ ⊤ :=
  (lt_of_le_of_lt (tile_upper hr hM e) ENNReal.ofReal_lt_top).ne

lemma occupancy_regular (hr : Intensity ρ) (hM : 0 < M) : Regular M (occupancy ρ M) := by
  refine ⟨hM,fun e => ?_,fun e => ?_⟩
  · have h := ENNReal.toReal_mono (tile_finite hr hM e) (hr.1 _)
    rw [tile_volume hM,ENNReal.toReal_ofReal (by positivity)] at h
    exact occupiedProb_mono h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (tile_upper hr hM e)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact (occupiedProb_le measureReal_nonneg).trans h

lemma region_measure (hr : Intensity ρ) (hM : 0 < M) (T : Config) :
    ρ.real (region M T) = ∑ e ∈ T, ρ.real (tile M e) :=
  measureReal_biUnion_finset (disjoint_tiles hM T) (fun _ _ => tile_measurable ..)
    (fun _ _ => tile_finite hr hM _)

lemma volume_intensity : Intensity volume :=
  ⟨le_rfl,by rw [two_smul]; exact le_add_of_nonneg_right bot_le⟩

end
end FirstBatch.IV.Poisson
