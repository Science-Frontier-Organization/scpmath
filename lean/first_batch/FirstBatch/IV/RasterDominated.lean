import FirstBatch.IV.RasterAverage

/-! # Upper domination by the continuous count and convergence of expectations -/

open MeasureTheory Filter Topology Finset
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω} {N M : ℕ}

/-- A pack of occupied squares lifts to a pack of actual intervals by choosing
one arbitrary point in each square. -/
lemma raster_dominated (h : coherent A ω) (M N : ℕ) :
    Grid.F (raster M N (A N ω)) ≤ F A ω N := by
  let R := raster M N (A N ω)
  let S := windowPoints 0 N (A (⌈(N:ℝ)⌉₊ + 1) ω)
  have H (e : Grid.Edge) (he : e ∈ R) : ∃ p ∈ S, pixel M p = e := by
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_inter.mp he).1
    obtain ⟨hp,hp₀,hp₁,hp₂⟩ := mem_filter.mp hp
    refine ⟨p,mem_filter.mpr ⟨?_,hp₀,hp₁,hp₂.le⟩,he⟩
    rw [Nat.ceil_natCast]
    rw [h N (N+1) (Nat.le_succ _)] at hp
    exact (mem_filter.mp hp).1
  choose! rep hrep he using H
  have hsep (i j : Grid.Edge) (hi : i ∈ R) (hj : j ∈ R) (hij : sep Grid.arc i j) :
      pairwiseFit (rep i) (rep j) := by
    rw [Grid.sep_iff (Grid.mem_window.mp (raster_inside _ _ _ hi)).2.1
      (Grid.mem_window.mp (raster_inside _ _ _ hj)).2.1,← he i hi,← he j hj] at hij
    rcases hij with hij|hij
    · exact Or.inl (le_of_not_gt (fun h => not_le.mpr hij (cell_mono M h.le)))
    · exact Or.inr (le_of_not_gt (fun h => not_le.mpr hij (cell_mono M h.le)))
  have hle : countPacks (sep Grid.arc) R ≤ countPacks pairwiseFit S := by
    apply card_le_card_of_surjOn (fun T => T.image (pixel M))
    intro T hT
    obtain ⟨ht,hp⟩ := mem_packs.mp hT
    refine ⟨T.image rep,mem_packs.mpr ⟨?_,?_⟩,?_⟩
    · intro p h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hrep _ (ht hi)
    · intro p hp' q hq hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      exact hsep _ _ (ht hi) (ht hj) (hp hi hj (ne_of_apply_ne rep hne))
    · dsimp only
      rw [image_image]
      exact (image_congr (g := id) fun i hi => he i (ht hi)).trans image_id
  exact Real.log_le_log (by exact_mod_cast countPacks_pos (sep Grid.arc) R)
    (by exact_mod_cast hle)

lemma raster_at_full (S : Cloud) (M N : ℕ) :
    raster M N S ∩ Grid.window 0 (N*M) = raster M N S :=
  inter_eq_left.mpr (raster_inside M N S)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def part (M : ℕ) (t : ℝ) (S : Grid.Config) :=
  Grid.F (S ∩ Grid.window 0 (atCell M t))

lemma part_le (M : ℕ) (t : ℝ) (S : Grid.Config) : part M t S ≤ Grid.F S :=
  logPacks_mono _ inter_subset_left

lemma part_nonneg (M : ℕ) (t : ℝ) (S : Grid.Config) : 0 ≤ part M t S :=
  Grid.F_nonneg _

theorem Process.part_power_limit (h : Process P A volume) {t : ℝ} (ht : t ≤ N) (k : ℕ) :
    Tendsto (fun M => (Grid.law M N).avg (fun S => part M t S ^ k)) atTop
      (𝓝 (∫ ω, (F A ω t)^k ∂P)) := by
  let f (M : ℕ) := fun ω => (part M t (raster M N (A N ω)))^k
  let g := fun ω => (F A ω N)^k
  have hh : Tendsto (fun M => ∫ ω, f M ω ∂P) atTop (𝓝 (∫ ω, (F A ω t)^k ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · filter_upwards [eventually_gt_atTop 0] with M hM
      exact (h.raster_avg hM N (fun S => part M t S ^ k)).1.aestronglyMeasurable
    · apply Eventually.of_forall
      intro M
      filter_upwards [h.consistent] with ω hω
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f M ω from
        pow_nonneg (part_nonneg _ _ _) _)]
      exact pow_le_pow_left₀ (part_nonneg _ _ _)
        ((part_le _ _ _).trans (raster_dominated hω M N)) _
    · exact (h.integrable_F_pow _ k).1
    · filter_upwards [h.raster_window ht 0] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with M hM
      rw [show atCell M 0 = 0 by simp [atCell]] at hM
      exact (congrArg (·^k) hM).symm
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact (h.raster_avg hM N (fun S => part M t S ^ k)).2

theorem Process.grid_power_limit (h : Process P A volume) (N k : ℕ) :
    Tendsto (fun M => (Grid.law M N).avg (fun S => Grid.F S ^ k)) atTop
      (𝓝 (∫ ω, (F A ω N)^k ∂P)) := by
  let f (M : ℕ) := fun ω => (Grid.F (raster M N (A N ω)))^k
  let g := fun ω => (F A ω N)^k
  have hh : Tendsto (fun M => ∫ ω, f M ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · filter_upwards [eventually_gt_atTop 0] with M hM
      exact (h.raster_avg hM N (fun S => Grid.F S ^ k)).1.aestronglyMeasurable
    · apply Eventually.of_forall
      intro M
      filter_upwards [h.consistent] with ω hω
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f M ω from
        pow_nonneg (Grid.F_nonneg _) _)]
      exact pow_le_pow_left₀ (Grid.F_nonneg _) (raster_dominated hω M N) _
    · exact (h.integrable_F_pow _ k).1
    · filter_upwards [h.raster_integers N] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with M hM
      have he := hM N le_rfl
      rw [raster_at_full] at he
      exact (congrArg (·^k) he).symm
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact (h.raster_avg hM N (fun S => Grid.F S ^ k)).2

end
end FirstBatch.IV.Poisson
