import FirstBatch.V.GeoSummary

/-! # Retry weights and a comparison of the two *functions* in Table 8.1

The result about the logarithmic reference function makes no claim
about the minimax risk of the external new-case experiment.
-/

namespace FirstBatch.V
open MeasureTheory Real Filter Topology Asymptotics
open scoped unitInterval
noncomputable section

theorem eq86 (ν : Measure I) [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b) :
    rate b (geoMix ν) = (∫ q, (∫ t, realRoot b t ∂geo q) / √b ∂ν) ∧
    (∫ q, (∫ t, realRoot b t ∂geo q) / √b ∂ν) ≤ retryRate b ν := by
  have e (q : I) : (∫ t, realRoot b t ∂geo q) / √b = rate b (geo q) := by
    rw [←eq25 _ hb,mul_div_cancel_left₀ _ (by positivity)]
  simp only [e,←geoMix_rate]
  exact ⟨trivial,(geo_comparison ν hb).2⟩

namespace Retry

theorem eq89_high {b : ℝ} (hb : 0 < b) (q : I) (hq : 1/b ≤ (q:ℝ)) :
    (perturb b).bias q = (1/32)/√(b*(q:ℝ)) ∧
    (q:ℝ) * (perturb b).bias q ^ 2 = (1/32)^2 / b := by
  have hp : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hq
  have h : 1 ≤ √(b*(q:ℝ)) := one_le_sqrt.mpr ((div_le_iff₀' hb).mp hq)
  have e : (perturb b).bias q = (1/32)/√(b*(q:ℝ)) := by
    change retryWeight b q / 32 = _
    rw [retryWeight,if_neg hp.ne',min_eq_right ((one_div_le_one_div_of_le zero_lt_one h).trans_eq
      (by norm_num))]
    ring
  rw [e]
  exact ⟨rfl,by rw [div_pow,sq_sqrt (by positivity)]; field_simp; ring⟩

theorem eq89_low {b : ℝ} (hb : 0 < b) (q : I) (hq : (q:ℝ) < 1/b) :
    (perturb b).bias q = 1/32 ∧ (q:ℝ) * (perturb b).bias q ^ 2 < (1/32)^2 / b := by
  have e : (perturb b).bias q = 1/32 := by
    change retryWeight b q / 32 = _
    rcases q.2.1.eq_or_lt with h|h
    · rw [retryWeight,if_pos h.symm]
    have hr : √(b*(q:ℝ)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using ((lt_div_iff₀' hb).mp hq).le⟩
    rw [retryWeight,if_neg h.ne',min_eq_left ((one_le_div (by positivity)).mpr hr)]
  rw [e]
  refine ⟨rfl,(mul_lt_mul_of_pos_right hq (by norm_num : (0:ℝ) < (1/32)^2)).trans_eq ?_⟩
  ring

theorem eq812 (ν : Measure I) [IsProbabilityMeasure ν] {B : ℝ} {A : Set (History → ℝ)}
    (cls : Between ν B A) (hb : 0 < B) : retryRate B ν / (32 * √10) ≤ rootRisk ν A := by
  have hr := (rate_range (geoMix ν) B).1
  have hm := (mass_range (geoMix ν) none).1
  refine (best_bounds (l := retryRate B ν / (32 * √10)) (cls.upper _ (rmsPlan none hb))
    (by positivity) (rms_uniform ν hb) ?_).1
  intro f hf r h g
  obtain ⟨a,w⟩ := cls.lower hf
  rw [←div_div,div_le_iff₀ (by positivity : (0:ℝ) < √10),mul_comm r]
  exact a.eq812 hb h w g

end Retry

private theorem eventually_log_pos :
    ∀ᶠ n : ℕ in atTop, 0 < log (n:ℝ) :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))).mono fun _ h => log_pos h

theorem power_faster {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (fun n : ℕ => (n:ℝ)^(-s)) =o[atTop] (fun n => log (n:ℝ)^(-r)) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_log_pos] with n hn
    exact fun h => False.elim ((Real.rpow_pos_of_pos hn _).ne' h)
  refine ((isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_log_pos] with n hn
  change log (n:ℝ)^r / (n:ℝ)^s = (n:ℝ)^(-s) / log (n:ℝ)^(-r)
  rw [rpow_neg (Nat.cast_nonneg _),rpow_neg hn.le,div_inv_eq_mul]
  ring

/-- The logarithmic column is a reference rate only. For β=1/2 the
right side simplifies to 1/log n. -/
theorem PowerLaw.table_strict_comparison {ν : Measure I} [IsProbabilityMeasure ν] {β b₀ : ℝ}
    (h : PowerLaw ν β b₀) :
    Retry.adaptiveRisk ν =o[atTop] (fun n : ℕ => log (n:ℝ)^(-(2*β))) := by
  rcases lt_trichotomy β (1/2) with hl|he|hh
  · exact (h.table_low hl).isBigO.trans_isLittleO (power_faster h.exponent (2*β))
  · refine (h.table_critical he).isBigO.trans_isLittleO (isLittleO_of_tendsto' ?_ ?_)
    · filter_upwards [eventually_log_pos] with n hn
      exact fun e => False.elim ((Real.rpow_pos_of_pos hn _).ne' e)
    refine ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_log_pos] with n hn
    change log (n:ℝ)^(2:ℝ) / (n:ℝ)^(1/2:ℝ) = log (n:ℝ) / √(n:ℝ) / log (n:ℝ)^(-(2*β))
    rw [he,show (2:ℝ)*(1/2)=1 by norm_num,rpow_neg hn.le,rpow_one,←sqrt_eq_rpow,
      rpow_two,div_inv_eq_mul]
    ring
  · refine (h.table_high hh).isBigO.trans_isLittleO ?_
    have e (n : ℕ) : 1 / √(n:ℝ) = (n:ℝ)^(-(1/2:ℝ)) := by
      rw [rpow_neg (Nat.cast_nonneg n),←sqrt_eq_rpow,one_div]
    simp only [e]
    exact power_faster (by norm_num) _

end
end FirstBatch.V
