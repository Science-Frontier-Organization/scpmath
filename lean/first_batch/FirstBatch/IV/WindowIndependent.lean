import FirstBatch.IV.StableEvents
import FirstBatch.IV.CLTWindows

/-! # Independence of disjoint log-count windows for continuous Poisson processes -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane}

private lemma all_factors (g : ι → Prop) (I : Finset ι) :
    (@ite ℝ (∀ i ∈ I, g i) (Classical.propDecidable _) 1 0) = ∏ i ∈ I, if g i then (1:ℝ) else 0 := by
  split
  · rename_i h
    exact (prod_eq_one fun i hi => if_pos (h i hi)).symm
  · rename_i h
    push_neg at h
    obtain ⟨i,hi,hn⟩ := h
    exact (prod_eq_zero hi (if_neg hn)).symm

lemma window_product (p : Chances Grid.Edge) (C : Grid.Config)
    (W : ι → Grid.Config) (D : ι → Set ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (hc : ∀ i, W i ⊆ C) (I : Finset ι) :
    (bits p C).prob (fun S => ∀ i ∈ I, Grid.F (S ∩ W i) ∈ D i) =
      ∏ i ∈ I, (bits p C).prob (fun S => Grid.F (S ∩ W i) ∈ D i) := by
  let f := fun (i : ι) (S : Grid.Config) => if Grid.F S ∈ D i then (1:ℝ) else 0
  refine Eq.trans ?_ ((Grid.product_law p C W f hd hc I).trans ?_)
  · exact FiniteLaw.avg_congr _ fun S _ =>
      all_factors (fun i => Grid.F (S ∩ W i) ∈ D i) I
  · exact prod_congr rfl fun i _ => (avg_bits_restrict p (hc i) (f i)).symm

/-- The time axis need not be bounded. Each finite subfamily is handled
on one large triangle. The independent windows need not have equal length. -/
theorem Process.logZ_independent (h : Process P A ρ) (hr : Intensity ρ)
    (s t : ι → ℝ) (hd : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) :
    iIndepFun (fun i ω => logZ A ω (s i) (t i)) P := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro I D _
  let N := I.sup fun i => ⌈t i⌉₊
  let W (M : ℕ) (i : ι) := Grid.window (atCell M (s i)) (min (atCell M (t i)) (N*M))
  let E (i : ι) := {ω | logZ A ω (s i) (t i) ∈ D i}
  let B (i : ι) (M : ℕ) := {S : Grid.Config | Grid.F (S ∩ W M i) ∈ D i}
  let C (M : ℕ) := bits (occupancy ρ M) (Grid.window 0 (N*M))
  have hm (i : ι) (hi : i ∈ I) : t i ≤ N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_sup (f := fun j => ⌈t j⌉₊) hi))
  have he (i) (hi : i ∈ I) : ∀ᵐ ω ∂P, ∀ᶠ M in atTop,
      raster M N (A N ω) ∈ B i M ↔ ω ∈ E i := by
    filter_upwards [h.raster_window (hm i hi) (s i)] with ω hω
    filter_upwards [hω] with M hM
    have hl := cell_mono M (hm i hi)
    rw [cell_nat] at hl
    simp only [B,E,W,Set.mem_setOf_eq,min_eq_left hl,hM]
  have hp : Tendsto (fun M => ∏ i ∈ I, (C M).prob (fun S => S ∈ B i M)) atTop
      (𝓝 (∏ i ∈ I, P.real (E i))) :=
    tendsto_finset_prod _ fun i hi => h.stable_prob hr N (B i) (E i) (he i hi)
  have he' : ∀ᵐ ω ∂P, ∀ᶠ M in atTop,
      raster M N (A N ω) ∈ {S | ∀ i ∈ I, S ∈ B i M} ↔ ω ∈ ⋂ i ∈ I, E i := by
    have hu : ∀ᵐ ω ∂P, ∀ i ∈ I, ∀ᶠ M in atTop, raster M N (A N ω) ∈ B i M ↔ ω ∈ E i :=
      (eventually_all_finset I).mpr he
    filter_upwards [hu] with ω hω
    rw [← eventually_all_finset] at hω
    filter_upwards [hω] with M hM
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    exact forall_congr' fun i => forall_congr' fun hi => hM i hi
  have hu := h.stable_prob hr N (fun M => {S | ∀ i ∈ I, S ∈ B i M}) (⋂ i ∈ I, E i) he'
  have hdis (M) (i j) (hne : i ≠ j) : Disjoint (W M i) (W M j) := by
    rcases hd i j hne with hl|hl
    · exact Grid.window_disjoint ((min_le_left _ _).trans (cell_mono _ hl))
    · exact (Grid.window_disjoint ((min_le_left _ _).trans (cell_mono _ hl))).symm
  have hsub (M) (i) : W M i ⊆ Grid.window 0 (N*M) :=
    Grid.window_mono (Nat.zero_le _) (min_le_right _ _)
  have heq := tendsto_nhds_unique (hu.congr fun M =>
    window_product (occupancy ρ M) _ (W M) D (hdis M) (hsub M) I) hp
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _)).mp
  rw [ENNReal.toReal_prod]
  exact heq

set_option maxHeartbeats 420000 in
theorem Process.logZ_indep (h : Process P A ρ) (hr : Intensity ρ)
    {s t u v : ℝ} (hu : t ≤ u) :
    IndepFun (fun ω => logZ A ω s t) (fun ω => logZ A ω u v) P := by
  let l := fun i : Bool => if i then u else s
  let r := fun i : Bool => if i then v else t
  have hd : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i := by
    intro i j hne
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact Or.inl hu
    · exact Or.inr hu
    · exact (hne rfl).elim
  have hh := (h.logZ_independent hr l r hd).indepFun (show false ≠ true by decide)
  simp only [l,r,Bool.false_eq_true,if_false,if_true] at hh
  exact hh

end
end FirstBatch.IV.Poisson
