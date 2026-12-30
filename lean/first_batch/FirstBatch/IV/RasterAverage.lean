import FirstBatch.IV.RasterLimit
import FirstBatch.IV.Occupancy
import FirstBatch.IV.CLTPoissonMeasurable

/-! # Integrating finite raster bounds on a continuous point-process space -/

open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℕ → Ω → Cloud} {N M : ℕ} {C : ℝ}

/-- A common Fatou argument for eventual pathwise upper bounds. -/
theorem eventual_bound {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (my : AEMeasurable Y P) (hy : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Y ω ≤ X n ω)
    (mx : ∀ n, Measurable (X n)) (hx : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω)
    (hi : ∀ n, Integrable (X n) P) (hu : ∀ n, (∫ ω, X n ω ∂P) ≤ C) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ C := by
  let f (n : ℕ) := fun ω => ENNReal.ofReal (X n ω)
  have hf : ∀ n, Measurable (f n) := fun n => (mx n).ennreal_ofReal
  have hh : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) ≤ ENNReal.ofReal C := by
    refine le_trans (b := ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [he] with ω hω
      apply le_liminf_of_le (by isBoundedDefault)
      exact hω.mono fun _ hn => ENNReal.ofReal_le_ofReal hn
    · refine (lintegral_liminf_le hf).trans (liminf_le_of_le (h := ?_))
      intro a ha
      obtain ⟨n,hn⟩ := ha.exists
      apply hn.trans
      rw [show (∫⁻ ω, f n ω ∂P) = ENNReal.ofReal (∫ ω, X n ω ∂P) from
        (ofReal_integral_eq_lintegral_ofReal (hi n) (hx n)).symm]
      exact ENNReal.ofReal_le_ofReal (hu n)
  have hI : Integrable Y P := ⟨my.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hy).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  have hc := (integral_nonneg_of_ae (hx 0)).trans (hu 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hy] at hh
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff hc).mp hh⟩

lemma raster_inside (M N : ℕ) (S : Cloud) :
    raster M N S ⊆ Grid.window 0 (N*M) := Finset.inter_subset_right

variable [IsProbabilityMeasure P]

theorem Process.raster_avg (h : Process P A volume) (hM : 0 < M) (N : ℕ)
    (f : Grid.Config → ℝ) :
    Integrable (fun ω => f (raster M N (A N ω))) P ∧
    (∫ ω, f (raster M N (A N ω)) ∂P) = (Grid.law M N).avg f := by
  have hm := h.raster_measurable hM N
  have he := h.raster_law hM N
  have mf : Measurable f := fun _ _ => MeasurableSpace.measurableSet_top
  constructor
  · rw [← Function.comp_def (f := f),← integrable_map_measure mf.aestronglyMeasurable
      hm.aemeasurable,he]
    exact FiniteLaw.integrable _ _
  · rw [← integral_map hm.aemeasurable mf.aestronglyMeasurable,he]
    exact FiniteLaw.integral_eq _ _

theorem Process.raster_bound (h : Process P A volume) {Y : Ω → ℝ}
    (my : AEMeasurable Y P) (hy : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (M : ℕ → ℕ) (hm : ∀ n, 0 < M n) (f : ℕ → Grid.Config → ℝ)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Y ω ≤ f n (raster (M n) N (A N ω)))
    (hn : ∀ n S, S ⊆ Grid.window 0 (N*M n) → 0 ≤ f n S)
    (hu : ∀ n, (Grid.law (M n) N).avg (f n) ≤ C) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ C := by
  have mf : ∀ n, Measurable (f n) := fun _ _ _ => MeasurableSpace.measurableSet_top
  exact eventual_bound my hy he
    (fun n => (mf n).comp (h.raster_measurable (hm n) N))
    (fun n => ae_of_all _ fun ω => hn n _ (raster_inside _ _ _))
    (fun n => (h.raster_avg (hm n) N (f n)).1)
    (fun n => (h.raster_avg (hm n) N (f n)).2.trans_le (hu n))

theorem Process.integrable_F_pow (h : Process P A volume) (t : ℝ) (k : ℕ) :
    Integrable (fun ω => (F A ω t)^k) P ∧
      (∫ ω, (F A ω t)^k ∂P) ≤ ((⌈t⌉₊:ℝ)^2+k)^k := by
  refine h.raster_bound (N := ⌈t⌉₊) ((h.F_coord t).pow_const k)
    (ae_of_all _ fun ω => pow_nonneg (F_nonneg _ _ _) _)
    (fun n => n+1) Nat.succ_pos (fun _ S => (Grid.F S)^k) ?_ ?_ ?_
  · filter_upwards [h.raster_window (Nat.le_ceil t) 0] with ω hω
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hω] with n hn
    rw [F,← hn]
    exact pow_le_pow_left₀ (Grid.F_nonneg _) (logPacks_mono _ Finset.inter_subset_left) _
  · exact fun _ _ _ => pow_nonneg (Grid.F_nonneg _) _
  · exact fun n => Grid.raw_moment (Nat.succ_pos n) _ _

theorem Process.integrable_F (h : Process P A volume) (t : ℝ) :
    Integrable (fun ω => F A ω t) P := by
  simpa using (h.integrable_F_pow t 1).1

end
end FirstBatch.IV.Poisson
