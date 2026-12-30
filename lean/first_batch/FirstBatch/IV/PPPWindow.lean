import FirstBatch.IV.PPPTriangle
import FirstBatch.IV.PPPMoments
import FirstBatch.IV.PPPCut

/-! # IV §3.1. The expected number of intervals and finite moments of log Z -/

namespace FirstBatch.IV.Poisson.Process
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {ρ : Measure Plane} {N : ℕ} {D : Set Plane} {s t : ℝ}

theorem count_mean (h : Process P A ρ) (hr : Intensity ρ)
    (mD : MeasurableSet D) (hD : D ⊆ triangle N) :
    Integrable (fun ω => (countIn D (A N ω):ℝ)) P ∧
    (∫ ω, (countIn D (A N ω):ℝ) ∂P) = ρ.real D := by
  have mf := (h.count_measurable mD hD).aemeasurable (μ := P)
  have mg := measurable_of_countable (fun n : ℕ => (n:ℝ))
  constructor
  · apply (integrable_map_measure mg.aestronglyMeasurable mf).mp
    rw [h.count_law hr mD hD]
    exact (PPP.poisson_first_moment _).1
  · rw [← integral_map mf mg.aestronglyMeasurable,h.count_law hr mD hD,
      (PPP.poisson_first_moment _).2,ENNReal.coe_toNNReal_eq_toReal]
    rfl

theorem window_count_mean (h : Process P A volume) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t < N) :
    Integrable (fun ω => ((windowPoints s t (A N ω)).card:ℝ)) P ∧
    (∫ ω, ((windowPoints s t (A N ω)).card:ℝ) ∂P) = (t-s)^2 / 2 := by
  have he := h.count_mean intensity_volume (wedge_measurable s t) (wedge_subset hs ht)
  rw [Measure.real,wedge_area hst,ENNReal.toReal_ofReal (by positivity)] at he
  simpa only [count_wedge] using he

theorem count_exp_integrable (h : Process P A ρ) (hr : Intensity ρ)
    (mD : MeasurableSet D) (hD : D ⊆ triangle N) (a : ℝ) :
    Integrable (fun ω => exp (countIn D (A N ω)*a)) P := by
  have mf := (h.count_measurable mD hD).aemeasurable (μ := P)
  have mg := measurable_of_countable (fun n : ℕ => exp (n*a))
  apply (integrable_map_measure mg.aestronglyMeasurable mf).mp
  rw [h.count_law hr mD hD]
  exact (PPP.poisson_mgf _ _).1

/-- The count bound is combined with measurability of the raster limit.
This step only uses the window approximation and holds before any CLT. -/
theorem logZ_exp_integrable (h : Process P A ρ) (hr : Intensity ρ) (hs : 0 ≤ s) (t : ℝ) :
    Integrable (fun ω => exp (logZ A ω s t)) P := by
  let N := ⌈t⌉₊+1
  have ht : t < (N:ℝ) := by
    unfold N
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil t]
  let f := fun M (S : Grid.Config) =>
    exp (Grid.F (S ∩ Grid.window (atCell M s) (atCell M t)))
  have hm : AEMeasurable (fun ω => exp (logZ A ω s t)) P := by
    apply aemeasurable_of_tendsto_metrizable_ae
      (f := fun n ω => f (n+1) (raster (n+1) N (A N ω))) atTop
    · intro n
      have mf : Measurable (f (n+1)) := fun _ _ => MeasurableSpace.measurableSet_top
      exact (mf.comp (h.raster_measurable (Nat.succ_pos n) _)).aemeasurable
    · filter_upwards [h.raster_window ht.le s] with ω ha
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_add_atTop_nat 1).eventually ha] with n hn
      exact congrArg Real.exp hn.symm
  refine (h.count_exp_integrable hr (wedge_measurable _ _) (wedge_subset hs ht)
    (Real.log 2)).mono' hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,count_wedge]
  exact logPacks_le pairwiseFit (windowPoints s t (A N ω))

theorem logZ_integrable_pow (h : Process P A ρ) (hr : Intensity ρ)
    (hs : 0 ≤ s) (t : ℝ) (k : ℕ) :
    Integrable (fun ω => logZ A ω s t ^ k) P := by
  have hi := h.logZ_exp_integrable hr hs t
  have hm : AEMeasurable (fun ω => logZ A ω s t) P := by
    simpa only [Real.log_exp] using hi.aemeasurable.log
  refine (hi.const_mul ((k:ℝ)^k)).mono' (hm.pow_const k).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (logZ_nonneg A ω s t) _)]
  exact Grid.pow_le_exp (logZ_nonneg A ω s t) k

theorem logZ_memLp (h : Process P A ρ) (hr : Intensity ρ)
    (hs : 0 ≤ s) (t : ℝ) {p : ℝ} (hp : 0 < p) :
    MemLp (fun ω => logZ A ω s t) (ENNReal.ofReal p) P := by
  have hi := h.logZ_exp_integrable hr hs t
  have hm : AEMeasurable (fun ω => logZ A ω s t) P := by
    simpa only [Real.log_exp] using hi.aemeasurable.log
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  refine (hi.const_mul (p^p)).mono' (hm.norm.pow_const p).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs,abs_of_nonneg (logZ_nonneg A ω s t)]
  exact Cut.rpow_le_exp (logZ_nonneg A ω s t) hp

end
end FirstBatch.IV.Poisson.Process
