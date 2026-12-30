import FirstBatch.IV.AnnealedGeom
import FirstBatch.IV.RasterDominated
import FirstBatch.IV.PPPWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The exact exponential moment of the continuous Poisson pack functional, (3.39)

The discrete mean is an average of two powers. Their scaling limits are
exp(t) and exp(-t). A pack of occupied boxes lifts to a pack in the
original cloud, providing domination for passage to the true count.
-/

open Finset MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section

namespace Grid

lemma log_sandwich {x : ℝ} (hx : 0 < 1+x) :
    x/(1+x) ≤ Real.log (1+x) ∧ Real.log (1+x) ≤ x := by
  refine ⟨?_,by linarith [Real.log_le_sub_one_of_pos hx]⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have he : x/(1+x) = 1 - (1+x)⁻¹ := by
    field_simp
  rw [he]
  linarith

lemma small_power_limit {x : ℕ → ℝ} {n : ℕ → ℕ} {t : ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hn : Tendsto (fun M => (n M:ℝ) * x M) atTop (𝓝 t)) :
    Tendsto (fun M => (1+x M)^(n M)) atTop (𝓝 (Real.exp t)) := by
  have hp : Tendsto (fun M => 1 + x M) atTop (𝓝 1) := by
    simpa only [add_zero] using hx.const_add 1
  have hp' := hp.eventually (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  have hl := hn.div hp one_ne_zero
  rw [div_one] at hl
  have he : Tendsto (fun M => (n M:ℝ) * Real.log (1+x M)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hn ?_ ?_
    · filter_upwards [hp'] with M hM
      rw [Pi.div_apply,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (log_sandwich hM).1 (Nat.cast_nonneg _)
    · filter_upwards [hp'] with M hM
      exact mul_le_mul_of_nonneg_left (log_sandwich hM).2 (Nat.cast_nonneg _)
  apply (Real.continuous_exp.continuousAt.tendsto.comp he).congr'
  filter_upwards [hp'] with M hM
  rw [Function.comp_apply,Real.exp_nat_mul,Real.exp_log hM]

lemma annealed_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun M => annealed M (Poisson.atCell M t)) atTop (𝓝 (Real.cosh t)) := by
  have h₁ := small_power_limit increment_zero (increment_cells ht)
  have h₂ := small_power_limit (x := fun M => -increment M)
    (n := fun M => Poisson.atCell M t) (t := -t)
    (by simpa using increment_zero.neg) (by simpa using (increment_cells ht).neg)
  rw [Real.cosh_eq]
  exact ((h₁.add h₂).div_const 2).congr fun M => (annealed_formula _ _).symm

end Grid

namespace Poisson
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {t : ℝ} {N : ℕ}

lemma part_annealed (ht : t ≤ N) (M : ℕ) :
    (Grid.law M N).avg (fun S => Real.exp (part M t S)) = Grid.annealed M (atCell M t) := by
  have hu := cell_mono M ht
  rw [cell_nat] at hu
  simp only [part,Grid.exp_F]
  exact avg_bits_restrict (Grid.base M) (Grid.window_mono le_rfl hu) Grid.Z

theorem Process.annealed_limit (h : Process P A volume) (ht : t ≤ N) :
    Tendsto (fun M => Grid.annealed M (atCell M t)) atTop
      (𝓝 (∫ ω, Real.exp (F A ω t) ∂P)) := by
  let f (M : ℕ) := fun ω => Real.exp (part M t (raster M N (A N ω)))
  let g := fun ω => Real.exp (F A ω N)
  have hh : Tendsto (fun M => ∫ ω, f M ω ∂P) atTop (𝓝 (∫ ω, Real.exp (F A ω t) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · filter_upwards [eventually_gt_atTop 0] with M hM
      exact (h.raster_avg hM N (fun S => Real.exp (part M t S))).1.aestronglyMeasurable
    · apply Eventually.of_forall
      intro M
      filter_upwards [h.consistent] with ω hω
      rw [Real.norm_of_nonneg (show 0 ≤ f M ω from (Real.exp_pos _).le)]
      exact Real.exp_le_exp.mpr ((part_le _ _ _).trans (raster_dominated hω M N))
    · exact h.logZ_exp_integrable intensity_volume le_rfl N
    · filter_upwards [h.raster_window ht 0] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with M hM
      rw [show atCell M 0 = 0 by simp [atCell]] at hM
      exact (congrArg Real.exp hM).symm
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact (h.raster_avg hM N (fun S => Real.exp (part M t S))).2.trans (part_annealed ht M)

theorem Process.exp_mean (h : Process P A volume) (ht : 0 ≤ t) :
    (∫ ω, Real.exp (F A ω t) ∂P) = Real.cosh t :=
  tendsto_nhds_unique (h.annealed_limit (Nat.le_ceil t)) (Grid.annealed_limit ht)

theorem Process.equation339 (h : Process P A volume) (ht : 0 ≤ t) :
    (∫ ω, Real.exp (F A ω t) ∂P) = ∫ ω, (Z A ω 0 t:ℝ) ∂P ∧
    HasSum (fun j : ℕ => t^(2*j) / ((2*j).factorial:ℝ)) (∫ ω, (Z A ω 0 t:ℝ) ∂P) ∧
    (∫ ω, (Z A ω 0 t:ℝ) ∂P) = Real.cosh t := by
  have he (ω : Ω) : Real.exp (F A ω t) = (Z A ω 0 t:ℝ) :=
    Real.exp_log (by exact_mod_cast countPacks_pos _ _)
  have hu := h.exp_mean ht
  simp_rw [he] at hu ⊢
  exact ⟨trivial,hu.symm ▸ Real.hasSum_cosh t,hu⟩

end Poisson
end
end FirstBatch.IV
