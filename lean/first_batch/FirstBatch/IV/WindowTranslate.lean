import FirstBatch.IV.StableEvents
import FirstBatch.IV.AnnealedGeom
import Mathlib.Probability.IdentDistrib

/-! # Translation invariance of the window count on the continuous Poisson space -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω Γ : Type*} {s t x : ℝ} {M N : ℕ}

lemma cell_sum_le (hs : 0 ≤ s) (ht : 0 ≤ t) (M : ℕ) :
    atCell M s + atCell M t ≤ atCell M (s+t) := by
  apply Nat.le_floor
  rw [Nat.cast_add,mul_add]
  exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))

lemma cell_sum_limit (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun M => ((atCell M s + atCell M t : ℕ):ℝ)/M) atTop (𝓝 (s+t)) := by
  simp only [Nat.cast_add,add_div]
  exact (Grid.cell_scale hs).add (Grid.cell_scale ht)

lemma cell_sum_comparison (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x) (he : x ≠ s+t) :
    ∀ᶠ M : ℕ in atTop, atCell M x < atCell M s + atCell M t ↔ x ≤ s+t := by
  rcases lt_or_gt_of_ne he with h|h
  · filter_upwards [(Grid.cell_scale hx).eventually_lt (cell_sum_limit hs ht) h,
      eventually_gt_atTop 0] with M hM hm
    exact iff_of_true (Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (by positivity)).mp hM)) h.le
  · exact Eventually.of_forall fun M => iff_of_false
      (not_lt.mpr ((cell_sum_le hs ht M).trans (cell_mono M h.le))) (not_le.mpr h)

def translated (M : ℕ) (s t : ℝ) :=
  Grid.window (atCell M s) (atCell M s + atCell M t)

variable [MeasurableSpace Ω] [MeasurableSpace Γ] {P : Measure Ω} {Q : Measure Γ}
    {A : ℕ → Ω → Cloud} {B : ℕ → Γ → Cloud} {ρ : Measure Plane}

theorem Process.translated_raster (h : Process P A ρ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s+t ≤ N) :
    ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
      Grid.F (raster M N (A N ω) ∩ translated M s t) = logZ A ω s (s+t) := by
  filter_upwards [h.consistent,h.valid,h.distinct,h.clear (s+t)] with ω hw hv hd hc
  have he : ∀ᶠ M : ℕ in atTop, ∀ y ∈ A N ω,
      (atCell M s ≤ atCell M y.1 ↔ s ≤ y.1) ∧
      (atCell M y.2 < atCell M s + atCell M t ↔ y.2 ≤ s+t) := by
    rw [eventually_all_finset]
    intro y hy
    obtain ⟨ha,hb,_⟩ := hv N y hy
    refine Eventually.and ?_ (cell_sum_comparison hs ht (ha.trans hb.le) (hc N y hy).2)
    rcases le_or_gt s y.1 with h'|h'
    · exact Eventually.of_forall fun M => iff_of_true (cell_mono M h') h'
    · exact (eventually_cell_lt ha h').mono fun _ hM =>
        iff_of_false (not_le.mpr hM) (not_le.mpr h')
  filter_upwards [eventually_accurate (hv N) (hd N),he] with M hM he
  exact (raster_subwindow (hv N) hM he).trans (window_clear hw hn s hc).symm

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem Process.window_prob (h : Process P A volume)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (D : Set ℝ) :
    Tendsto (fun M => (bits (Grid.base M) (Grid.window 0 (atCell M t))).prob
      (fun S => Grid.F S ∈ D)) atTop (𝓝 (P.real {ω | logZ A ω s (s+t) ∈ D})) := by
  let N := ⌈s+t⌉₊
  have hn : s+t ≤ N := Nat.le_ceil _
  let E (M : ℕ) := {S : Grid.Config | Grid.F (S ∩ translated M s t) ∈ D}
  have he := h.stable_prob volume_intensity N E {ω | logZ A ω s (s+t) ∈ D}
    (by
      filter_upwards [h.translated_raster hs ht hn] with ω hω
      filter_upwards [hω] with M hM
      simp only [E,Set.mem_setOf_eq,hM])
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hu : translated M s t ⊆ Grid.window 0 (N*M) := by
    refine Grid.window_mono (Nat.zero_le _) ((cell_sum_le hs ht M).trans ?_)
    rw [← cell_nat]
    exact cell_mono M hn
  rw [occupancy_volume hM]
  refine (avg_bits_restrict (Grid.base M) hu (fun S => if Grid.F S ∈ D then 1 else 0)).trans ?_
  unfold translated Grid.base
  rw [Grid.avg_shift]
  simp only [Grid.F_shift]
  rfl

/-- Allows different realizations of the Poisson process. -/
theorem Process.logZ_shift (h : Process P A volume) (q : Process Q B volume)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IdentDistrib (fun ω => logZ A ω s (s+t)) (fun ω => F B ω t) P Q := by
  refine ⟨h.logZ_measurable_aes _ _,q.F_coord _,?_⟩
  ext D hD
  rw [Measure.map_apply_of_aemeasurable (h.logZ_measurable_aes _ _) hD,
    Measure.map_apply_of_aemeasurable (q.F_coord _) hD]
  have he := tendsto_nhds_unique (h.window_prob hs ht D) (q.window_prob le_rfl ht D)
  rw [zero_add] at he
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp he

end
end FirstBatch.IV.Poisson
