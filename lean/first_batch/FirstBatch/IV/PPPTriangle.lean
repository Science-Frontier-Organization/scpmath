import FirstBatch.IV.PPPUniversal
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # IV §3.1. The intensity density and the exact area of a window -/

namespace FirstBatch.IV.Poisson
open MeasureTheory ProbabilityTheory Real Set
open scoped Classical ENNReal NNReal
noncomputable section

/-- In particular, every measurable density taking values in [1,2]
satisfies the measure inequalities used throughout §3. -/
theorem intensity_of_density {r : Plane → ℝ} (hr : ∀ᵐ p ∂volume, r p ∈ Icc (1:ℝ) 2) :
    Intensity (volume.withDensity (fun p => ENNReal.ofReal (r p))) := by
  constructor
  · have h : (volume : Measure Plane).withDensity 1 ≤
        volume.withDensity (fun p => ENNReal.ofReal (r p)) := by
      apply withDensity_mono
      filter_upwards [hr] with p hp
      simpa using ENNReal.ofReal_le_ofReal hp.1
    rwa [withDensity_one] at h
  · have h : (volume : Measure Plane).withDensity (fun p => ENNReal.ofReal (r p)) ≤
        volume.withDensity (fun _ => (2:ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [hr] with p hp
      simpa using ENNReal.ofReal_le_ofReal hp.2
    rw [withDensity_const,show (2:ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm,add_smul,
      one_smul] at h
    rwa [two_smul]

def wedge (s t : ℝ) : Set Plane := {p | s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t}

lemma wedge_measurable (s t : ℝ) : MeasurableSet (wedge s t) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

lemma wedge_subset {s t : ℝ} {N : ℕ} (hs : 0 ≤ s) (ht : t < N) : wedge s t ⊆ triangle N :=
  fun _ hp => ⟨hs.trans hp.1,hp.2.1,hp.2.2.trans_lt ht⟩

lemma count_wedge (s t : ℝ) (C : Cloud) :
    countIn (wedge s t) C = (windowPoints s t C).card := by
  unfold countIn windowPoints
  congr 1
  ext p
  simp [wedge]

lemma wedge_slice (s t x : ℝ) :
    volume (Prod.mk x ⁻¹' wedge s t) = (Icc s t).indicator (fun y => ENNReal.ofReal (t-y)) x := by
  by_cases hs : s ≤ x
  · have he : Prod.mk x ⁻¹' wedge s t = Ioc x t := by
      ext y
      simp [wedge,hs]
    rw [he,volume_Ioc]
    by_cases ht : x ≤ t
    · rw [indicator_of_mem (show x ∈ Icc s t from ⟨hs,ht⟩)]
    · rw [indicator_of_not_mem (fun h => ht h.2),ENNReal.ofReal_eq_zero.mpr (by linarith)]
  · have he : Prod.mk x ⁻¹' wedge s t = ∅ := by
      ext y
      simp [wedge,hs]
    rw [he,measure_empty,indicator_of_not_mem (fun h => hs h.1)]

theorem wedge_area {s t : ℝ} (hst : s ≤ t) :
    volume (wedge s t) = ENNReal.ofReal ((t-s)^2 / 2) := by
  have hi : IntervalIntegrable (fun x : ℝ => t-x) volume s t :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hp : ∀ᵐ x ∂volume.restrict (Ioc s t), 0 ≤ t-x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr hx.2
  rw [Measure.volume_eq_prod,Measure.prod_apply (wedge_measurable _ _)]
  simp_rw [wedge_slice]
  rw [lintegral_indicator measurableSet_Icc,← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi.1 hp,← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const,integral_id,smul_eq_mul]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {s t : ℝ} {N : ℕ}

/-- The finite count described in §3.1, including zero-length windows. -/
theorem Process.window_count_law (h : Process P A volume) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t < N) :
    P.map (fun ω => (windowPoints s t (A N ω)).card) =
      poissonMeasure (((t-s)^2 / 2).toNNReal) := by
  have he := h.count_law intensity_volume (wedge_measurable s t) (wedge_subset hs ht)
  rw [wedge_area hst,← ENNReal.ofNNReal_toNNReal,ENNReal.toNNReal_coe] at he
  simpa only [count_wedge] using he

end
end FirstBatch.IV.Poisson
