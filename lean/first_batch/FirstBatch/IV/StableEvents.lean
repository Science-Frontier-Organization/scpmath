import FirstBatch.IV.RasterAverage
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Setwise convergence under almost sure eventual equality of raster observables -/

open MeasureTheory Finset Filter Topology
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane}

lemma stable_event {E : Set Ω} {B : ℕ → Set Ω}
    (hm : ∀ᶠ M in atTop, MeasurableSet (B M))
    (he : ∀ᵐ ω ∂P, ∀ᶠ M in atTop, ω ∈ B M ↔ ω ∈ E) :
    Tendsto (fun M => P.real (B M)) atTop (𝓝 (P.real E)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 hm
  let H := ⋃ i : ℕ, ⋂ M ≥ i, B (M+k)
  have hm' (M : ℕ) : MeasurableSet (B (M+k)) := hk _ (Nat.le_add_left _ _)
  have hu : MeasurableSet H := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun M => MeasurableSet.iInter fun _ => hm' M
  have ha : H =ᵐ[P] E := by
    filter_upwards [he] with ω hω
    obtain ⟨j,hj⟩ := eventually_atTop.1 hω
    apply propext
    change ω ∈ H ↔ ω ∈ E
    simp only [H,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · rintro ⟨i,hi⟩
      exact (hj (i+j+k) (by omega)).mp (hi _ (by omega))
    · exact fun h => ⟨j,fun M hM => (hj _ (by omega)).mpr h⟩
  have hv : Tendsto (fun M => P (B (M+k))) atTop (𝓝 (P H)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hu hm' ?_
    filter_upwards [he,ha] with ω hω hh
    filter_upwards [(tendsto_add_atTop_nat k).eventually hω] with M hM
    exact hM.trans (Iff.of_eq hh.symm)
  rw [measure_congr ha] at hv
  have ht : Tendsto (fun M => P (B M)) atTop (𝓝 (P E)) :=
    (tendsto_add_atTop_iff_nat k).mp hv
  exact (ENNReal.tendsto_toReal (measure_ne_top P E)).comp ht

theorem Process.stable_prob (h : Process P A ρ) (hr : Intensity ρ) (N : ℕ)
    (D : ℕ → Set Grid.Config) (E : Set Ω)
    (he : ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, raster M N (A N ω) ∈ D M ↔ ω ∈ E) :
    Tendsto (fun M => (bits (occupancy ρ M) (Grid.window 0 (N*M))).prob
      (fun S => S ∈ D M)) atTop (𝓝 (P.real E)) := by
  let B (M : ℕ) := {ω | raster M N (A N ω) ∈ D M}
  have md (M) : MeasurableSet (D M) := MeasurableSpace.measurableSet_top
  have mb : ∀ᶠ M : ℕ in atTop, MeasurableSet (B M) := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact h.raster_measurable hM N (md M)
  apply (stable_event mb he).congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [← FiniteLaw.toMeasure_real _ (D M),← h.raster_exact hr hM N,
    measureReal_def,measureReal_def,Measure.map_apply (h.raster_measurable hM N) (md M)]
  rfl

end
end FirstBatch.IV.Poisson
