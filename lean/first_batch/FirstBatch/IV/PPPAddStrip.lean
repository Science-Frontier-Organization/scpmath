import FirstBatch.IV.PPPAdd

/-! # The open short strip and its area, equation (3.36) -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section

def strip (T : ℝ) : Set Plane := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 < T ∧ z.2-z.1 ≤ 1}
def level (T : ℝ) := ⌈T⌉₊ + 1

lemma level_lt (T : ℝ) : T < level T := by
  rw [level,Nat.cast_succ]
  linarith [Nat.le_ceil T]

lemma strip_measurable (T : ℝ) : MeasurableSet (strip T) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)))

lemma strip_subset (T : ℝ) : strip T ⊆ triangle (level T) :=
  fun _ h => ⟨h.1.le,h.2.1,h.2.2.1.trans (level_lt T)⟩

lemma strip_finite (T : ℝ) : volume (strip T) ≠ ⊤ :=
  ne_top_of_le_ne_top (PPP.area_finite _) (measure_mono (strip_subset T))

lemma strip_slice (T x : ℝ) :
    volume (Prod.mk x ⁻¹' strip T) =
      (Ioc 0 T).indicator (fun y => ENNReal.ofReal (min 1 (T-y))) x := by
  by_cases h : x ∈ Ioc 0 T
  · rw [indicator_of_mem h]
    have h₁ : Ioo x (min (x+1) T) ⊆ Prod.mk x ⁻¹' strip T := by
      intro y hy
      obtain ⟨ha,hb⟩ := lt_min_iff.mp hy.2
      exact ⟨h.1,hy.1,hb,by dsimp; linarith⟩
    have h₂ : Prod.mk x ⁻¹' strip T ⊆ Ioc x (min (x+1) T) := by
      intro y hy
      exact ⟨hy.2.1,le_min (by have := hy.2.2.2; dsimp at this; linarith) hy.2.2.1.le⟩
    have he : min (x+1) T - x = min 1 (T-x) := by
      rcases le_total (x+1) T with h' | h'
      · rw [min_eq_left h',min_eq_left (by linarith : (1:ℝ) ≤ T-x),add_sub_cancel_left]
      · rw [min_eq_right h',min_eq_right (by linarith : T-x ≤ 1)]
    exact le_antisymm ((measure_mono h₂).trans_eq (by rw [volume_Ioc,he]))
      ((show ENNReal.ofReal (min 1 (T-x)) = volume (Ioo x (min (x+1) T)) by
        rw [volume_Ioo,he]).trans_le (measure_mono h₁))
  · have he : Prod.mk x ⁻¹' strip T = ∅ :=
      Set.eq_empty_of_subset_empty fun _ hy => (h ⟨hy.1,(hy.2.1.trans hy.2.2.1).le⟩).elim
    rw [he,measure_empty,indicator_of_not_mem h]

theorem strip_area {T : ℝ} (hT : 1 ≤ T) :
    volume (strip T) = ENNReal.ofReal (T - 1/2) := by
  let f := fun x => min (1:ℝ) (T-x)
  have ht : 0 ≤ T := by linarith
  have hs : 0 ≤ T-1 := by linarith
  have hu : T-1 ≤ T := by linarith
  have hf : Continuous f := continuous_const.min (continuous_const.sub continuous_id)
  have hp : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact le_min zero_le_one (sub_nonneg.mpr hx.2)
  have h₁ : (∫ x in (0:ℝ)..T-1, f x) = T-1 := by
    rw [intervalIntegral.integral_of_le hs]
    have he : ∀ᵐ x ∂volume.restrict (Ioc 0 (T-1)), f x = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact min_eq_left (by linarith [hx.2])
    rw [integral_congr_ae he,← intervalIntegral.integral_of_le hs,intervalIntegral.integral_const]
    simp
  have h₂ : (∫ x in (T-1)..T, f x) = 1/2 := by
    rw [intervalIntegral.integral_of_le hu]
    have he : ∀ᵐ x ∂volume.restrict (Ioc (T-1) T), f x = T-x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact min_eq_right (by linarith [hx.1])
    rw [integral_congr_ae he,← intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const,integral_id,smul_eq_mul]
    ring
  rw [Measure.volume_eq_prod,Measure.prod_apply (strip_measurable _)]
  simp_rw [strip_slice]
  rw [lintegral_indicator measurableSet_Ioc]
  change (∫⁻ x in Ioc (0:ℝ) T, ENNReal.ofReal (f x)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.intervalIntegrable 0 T).1 hp,
    ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (T-1))
      (hf.intervalIntegrable _ _),h₁,h₂]
  congr 1
  ring

lemma strip_area_real {T : ℝ} (hT : 1 ≤ T) : volume.real (strip T) = T-1/2 := by
  rw [Measure.real,strip_area hT,ENNReal.toReal_ofReal (by linarith)]

end
end FirstBatch.IV.Poisson.AddOne
