import FirstBatch.IV.OccupancyMap
import FirstBatch.IV.OccupancyArea
import FirstBatch.IV.OccupancyFinite

open MeasureTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {M N : ℕ}

namespace Process

omit [IsProbabilityMeasure P] in
lemma raster_void (h : Process P A ρ) (hr : Intensity ρ) (hM : 0 < M) (N : ℕ)
    (T : Config) (hT : T ⊆ window 0 (N*M)) :
    P.real {ω | raster M N (A N ω) ∩ T = ∅} =
    (bits (occupancy ρ M) (window 0 (N*M))).avg (fun S => emptyBox T S) := by
  have e : {ω | raster M N (A N ω) ∩ T = ∅} =
      {ω | avoids (A N ω) (region M T)} := Set.ext fun _ => raster_empty_iff hM _ hT
  rw [e,Measure.real,h.void N _ (region_measurable ..) (region_subset hM hT),
    ENNReal.toReal_ofReal (Real.exp_pos _).le,occupancy,
    avg_emptyBox_exp hT (fun _ _ => measureReal_nonneg)]
  rw [←region_measure hr hM]
  rfl

/-- All non-diagonal occupations jointly, including their independence.
Finite void probabilities determine this law even when cell intensities vary. -/
theorem raster_exact (h : Process P A ρ) (hr : Intensity ρ) (hM : 0 < M) (N : ℕ) :
    P.map (fun ω => raster M N (A N ω)) =
      (bits (occupancy ρ M) (window 0 (N*M))).toMeasure :=
  bits_of_void P _ (h.raster_measurable hM N) (fun _ => raster_subset ..)
    _ (h.raster_void hr hM N)

theorem raster_law (h : Process P A volume) (hM : 0 < M) (N : ℕ) :
    P.map (fun ω => raster M N (A N ω)) = (Grid.law M N).toMeasure := by
  rw [h.raster_exact volume_intensity hM,occupancy_volume hM]
  rfl

theorem raster_density (h : Process P A ρ) (hr : Intensity ρ) (hM : 0 < M) (N : ℕ) :
    ∃ p : Chances Edge, Grid.Regular M p ∧ P.map (fun ω => raster M N (A N ω)) =
      (bits p (Grid.window 0 (N*M))).toMeasure :=
  ⟨occupancy ρ M,occupancy_regular hr hM,h.raster_exact hr hM N⟩

#print axioms raster_measurable
#print axioms raster_law
#print axioms raster_density

end Process

end
end FirstBatch.IV.Poisson
