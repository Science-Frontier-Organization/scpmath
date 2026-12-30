import FirstBatch.V.GeoMoments
import Mathlib.Analysis.Asymptotics.Theta

/-! # The square-root rate criterion for arbitrary propensity laws

Multiplying the retry weight by √B gives the truncation of q^(-1/2)
at √B. Monotone convergence also handles q = 0 without a separate
assumption on the mass at that point. -/

namespace FirstBatch.V
open MeasureTheory Real Asymptotics Filter
open scoped unitInterval ENNReal
noncomputable section

variable (ν : Measure I) [IsProbabilityMeasure ν] {B : ℝ}

theorem retryWeight_truncated (hB : 0 < B) (q : I) :
    min (ENNReal.ofReal (√B)) (inverseMoment (1/2) q) =
      ENNReal.ofReal (√B * retryWeight B q) := by
  rcases q.2.1.eq_or_lt with hq|hq
  · rw [show q = 0 from Subtype.ext hq.symm,inverseMoment_zero (by norm_num),
      min_eq_left le_top,retryWeight_zero,mul_one]
  have hf : Monotone ENNReal.ofReal := fun _ _ h => ENNReal.ofReal_le_ofReal h
  have hz : √B * (1 / (√B * √(q:ℝ))) = (√(q:ℝ))⁻¹ := by field_simp
  rw [inverseMoment_pos _ hq,rpow_neg hq.le,← sqrt_eq_rpow,← hf.map_min,
    retryWeight,if_neg hq.ne',sqrt_mul hB.le,mul_min_of_nonneg _ _ (sqrt_nonneg _),mul_one,hz]

theorem retryRate_truncated (hB : 0 < B) :
    (∫⁻ q, min (ENNReal.ofReal (√B)) (inverseMoment (1/2) q) ∂ν) =
      ENNReal.ofReal (√B * retryRate B ν) := by
  have hi : Integrable (retryWeight B) ν := bounded_int (meas_retryWeight B) (retryWeight_range B)
  rw [retryRate,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (Eventually.of_forall fun q => mul_nonneg (sqrt_nonneg _) (retryWeight_range _ q).1)]
  exact lintegral_congr (retryWeight_truncated hB)

omit [IsProbabilityMeasure ν] in
theorem retryMoment_iSup :
    retryMoment (1/2) ν = ⨆ n : ℕ, ∫⁻ q, min (n:ℝ≥0∞) (inverseMoment (1/2) q) ∂ν := by
  have hm : Monotone (fun n : ℕ => fun q : I => min (n:ℝ≥0∞) (inverseMoment (1/2) q)) :=
    fun _ _ h _ => min_le_min (Nat.cast_le.mpr h) le_rfl
  rw [← lintegral_iSup (fun n => measurable_const.min (meas_inverseMoment _)) hm]
  refine lintegral_congr fun q => ?_
  change inverseMoment (1/2) q = ⨆ n : ℕ, (n:ℝ≥0∞) ⊓ inverseMoment (1/2) q
  rw [← iSup_inf_eq,ENNReal.iSup_natCast,top_inf_eq]

theorem retryRate_lower (hB : 1 ≤ B) : 1/√B ≤ retryRate B ν := by
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have h1 : 1/√B ≤ 1 := (div_le_one (by positivity)).mpr (one_le_sqrt.mpr hB)
  have hq (q : I) : 1/√B ≤ retryWeight B q := by
    rcases q.2.1.eq_or_lt with h|h
    · rw [retryWeight,if_pos h.symm]
      exact h1
    rw [retryWeight,if_neg h.ne']
    exact le_min h1 (one_div_le_one_div_of_le (by positivity)
      (sqrt_le_sqrt (mul_le_of_le_one_right hB'.le q.2.2)))
  have hi : Integrable (retryWeight B) ν := bounded_int (meas_retryWeight B) (retryWeight_range B)
  simpa [retryRate] using integral_mono (integrable_const (1/√B)) hi hq

theorem retryRate_upper (hB : 0 < B) (hm : retryMoment (1/2) ν < ∞) :
    retryRate B ν ≤ (retryMoment (1/2) ν).toReal / √B := by
  rw [le_div_iff₀ (by positivity),mul_comm,← ENNReal.ofReal_le_iff_le_toReal hm.ne,
    ← retryRate_truncated ν hB]
  exact lintegral_mono fun _ => min_le_right ..

variable {α : Type*} {L : Filter α} [L.NeBot] {budget : α → ℝ}

theorem retry_root_criterion_along (hb : Tendsto budget L atTop) :
    (fun i => retryRate (budget i) ν) =O[L] (fun i => 1/√(budget i)) ↔
      retryMoment (1/2) ν < ∞ := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := isBigO_iff.mp h
    rw [retryMoment_iSup]
    refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := C))
    intro n
    obtain ⟨i,hu,hb₀,hb₃⟩ := (hC.and ((hb.eventually (eventually_gt_atTop 0)).and
      (hb.eventually (eventually_ge_atTop ((n:ℝ)^2))))).exists
    let b := budget i
    change 0 < b at hb₀
    have hb₁ : (n:ℝ) ≤ √b := by
      simpa only [sqrt_sq (Nat.cast_nonneg n)] using
        sqrt_le_sqrt (show (n:ℝ)^2 ≤ b from hb₃)
    have hb₂ : (n:ℝ≥0∞) ≤ ENNReal.ofReal (√b) := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hb₁
    change ‖retryRate b ν‖ ≤ C*‖1/√b‖ at hu
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (retryRate_range ν b).1,
      abs_of_pos (by positivity : 0 < 1/√b),← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
      mul_comm] at hu
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hu)
    rw [← retryRate_truncated ν hb₀]
    exact lintegral_mono fun _ => min_le_min hb₂ le_rfl
  · intro h
    apply IsBigO.of_bound (retryMoment (1/2) ν).toReal
    filter_upwards [hb.eventually (eventually_gt_atTop (0:ℝ))] with i hi
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (retryRate_range ν (budget i)).1,
      abs_of_pos (by positivity : 0 < 1/√(budget i)),← mul_div_assoc,mul_one]
    exact retryRate_upper ν hi h

theorem retry_root_theta_along (hb : Tendsto budget L atTop) :
    (fun i => retryRate (budget i) ν) =Θ[L] (fun i => 1/√(budget i)) ↔
      retryMoment (1/2) ν < ∞ := by
  refine ⟨fun h => (retry_root_criterion_along ν hb).mp h.isBigO,fun h =>
    ⟨(retry_root_criterion_along ν hb).mpr h,?_⟩⟩
  apply IsBigO.of_bound 1
  filter_upwards [hb.eventually (eventually_ge_atTop (1:ℝ))] with i hi
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (retryRate_range ν (budget i)).1,
    abs_of_nonneg (by positivity : 0 ≤ 1/√(budget i)),one_mul]
  exact retryRate_lower ν hi

theorem retry_root_criterion :
    (fun B : ℕ => retryRate B ν) =O[atTop] (fun B => 1/√(B:ℝ)) ↔ retryMoment (1/2) ν < ∞ :=
  retry_root_criterion_along ν tendsto_natCast_atTop_atTop

theorem retry_root_theta_iff :
    (fun B : ℕ => retryRate B ν) =Θ[atTop] (fun B => 1/√(B:ℝ)) ↔ retryMoment (1/2) ν < ∞ :=
  retry_root_theta_along ν tendsto_natCast_atTop_atTop

end
end FirstBatch.V
