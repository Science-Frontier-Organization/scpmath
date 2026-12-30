import FirstBatch.IV.CLTPoissonClock

/-! # IV §4.3. Measurability of the individual coordinates -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : Measure Plane} {A : ℕ → Ω → Cloud}

lemma Process.logZ_measurable_aes (p : Process P A ρ) (s t : ℝ) :
    AEMeasurable (fun ω => logZ A ω s t) P := by
  let n := ⌈t⌉₊
  let g (m : ℕ) (S : Config) :=
    Grid.F (S ∩ Grid.window (atCell (m+1) s) (atCell (m+1) t))
  let f := fun m ω => g m (raster (m+1) n (A n ω))
  apply aemeasurable_of_tendsto_metrizable_ae (f := f) atTop
  · intro m
    have hg : Measurable (g m) := fun _ _ => MeasurableSpace.measurableSet_top
    exact (hg.comp (p.raster_measurable (Nat.succ_pos m) n)).aemeasurable
  · filter_upwards [p.raster_window (Nat.le_ceil t) s] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hω] with m hm
    exact hm.symm

lemma Process.F_coord (p : Process P A ρ) (t : ℝ) :
    AEMeasurable (fun ω => F A ω t) P := p.logZ_measurable_aes 0 t

lemma Process.Y_coord (p : Process P A ρ) (μ v T t : ℝ) :
    AEMeasurable (fun ω => Y A μ v T ω t) P :=
  ((p.F_coord (T*t)).sub_const _).div_const _

lemma Process.lineY_coord (p : Process P A ρ) (μ v T t : ℝ) :
    AEMeasurable (fun ω => lineY A μ v T ω t) P := by
  unfold lineY interpolate
  apply AEMeasurable.const_mul
  apply (p.Y_coord ..).add
  apply Finset.aemeasurable_sum
  intro i _
  exact ((p.Y_coord ..).sub (p.Y_coord ..)).const_mul _


end
end FirstBatch.IV.Poisson
