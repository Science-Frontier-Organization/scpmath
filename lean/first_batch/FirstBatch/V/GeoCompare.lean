import FirstBatch.V.GeoMean

/-! # Comparing retry and waiting-time weights (8.6) and (8.13)

We prove both constants for arbitrary positive real budgets, then integrate
over the full law of the propensity, including an arbitrary atom at zero. -/

namespace FirstBatch.V
open MeasureTheory Real Filter
open scoped unitInterval ENNReal
noncomputable section

variable {q : I} {b : ℝ} {k : ℕ}

theorem geo_half_tail (hq : 0 < (q:ℝ)) :
    1/2 ≤ (geo q).real {t | ⌈1/(2*(q:ℝ))⌉₊ ≤ t ∨ t = 0} := by
  let k := ⌈1/(2*(q:ℝ))⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hn : ((k-1:ℕ):ℝ) < 1/(2*(q:ℝ)) := by
    rw [Nat.cast_sub hk,Nat.cast_one]
    have ht : (k:ℝ) < 1/(2*(q:ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rw [lt_div_iff₀ (by positivity)] at hn
  rw [geo_tail_real q hk,sub_eq_add_neg]
  exact le_trans (by linarith) (one_add_mul_le_pow (a := -(q:ℝ))
    (by linarith [q.2.2]) (k-1))

private theorem geo_large_weight (hb : 0 < b) (hq : 0 < (q:ℝ)) (t : ℕ)
    (ht : ⌈1/(2*(q:ℝ))⌉₊ ≤ t ∨ t = 0) :
    min 1 (1 / √(2*b*(q:ℝ))) ≤ weight b t := by
  unfold weight
  split
  next => exact min_le_left ..
  next he =>
    have hh : 1/(2*(q:ℝ)) ≤ (t:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (ht.resolve_right he))
    refine min_le_min le_rfl (le_of_sq_le_sq ?_ (by positivity))
    rw [div_pow,one_pow,sq_sqrt (by positivity),div_pow,sq_sqrt (by positivity),sq_sqrt hb.le]
    calc
      _ = (1/(2*(q:ℝ))) / b := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right hh hb.le

private theorem geo_scale_weight (hq : 0 < (q:ℝ)) :
    (1/(2*√2)) * retryWeight b q ≤ min 1 (1 / √(2*b*(q:ℝ))) * (1/2) := by
  have hs : 1 ≤ √2 := one_le_sqrt.mpr (by norm_num)
  have hm : (1/√2) * retryWeight b q ≤ min 1 (1 / √(2*b*(q:ℝ))) := by
    apply le_min
    · exact mul_le_one₀ ((one_div_le_one_div_of_le zero_lt_one hs).trans_eq (by norm_num))
        (retryWeight_range b q).1 (retryWeight_range b q).2
    · rw [retryWeight,if_neg hq.ne']
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
      rw [mul_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      ring
  rw [show (1:ℝ)/(2*√2) * retryWeight b q = (1/√2 * retryWeight b q)*(1/2) by ring]
  exact mul_le_mul_of_nonneg_right hm (by norm_num)

theorem geo_rate_lower (hb : 0 < b) (q : I) :
    (1/(2*√2)) * retryWeight b q ≤ rate b (geo q) := by
  rcases q.2.1.eq_or_lt with h | hq
  · rw [show q = 0 from Subtype.ext h.symm,retryWeight_zero,rate,geo_zero,integral_dirac]
    simp only [weight,↓reduceIte,mul_one]
    rw [div_le_iff₀ (by positivity)]
    linarith [show 1 ≤ √2 from one_le_sqrt.mpr (by norm_num)]
  let E := {t : ℕ | ⌈1/(2*(q:ℝ))⌉₊ ≤ t ∨ t = 0}
  let c := min 1 (1 / √(2*b*(q:ℝ)))
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have he : (∫ t, E.indicator (fun _ => c) t ∂geo q) = c * (geo q).real E := by
    rw [integral_indicator_const c hE,smul_eq_mul,mul_comm]
  refine (geo_scale_weight hq).trans ((mul_le_mul_of_nonneg_left (geo_half_tail hq)
    (show 0 ≤ c by unfold c; positivity)).trans ?_)
  change c * (geo q).real E ≤ _
  rw [← he]
  apply integral_mono ((integrable_const c).indicator hE)
    (bounded_int (measurable_of_countable _) (weight_range b))
  intro t
  rw [Set.indicator_apply]
  split
  next ht => exact geo_large_weight hb hq t ht
  next => exact (weight_range b t).1

@[fun_prop] theorem meas_geo_rate (b : ℝ) : Measurable (fun q => rate b (geo q)) := by
  have he (q) : rate b (geo q) = (∫⁻ t, ENNReal.ofReal (weight b t) ∂geo q).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun t => (weight_range b t).1))
      (measurable_of_countable _).aestronglyMeasurable
  simp_rw [he]
  exact ((Measure.measurable_lintegral (measurable_of_countable _)).comp meas_geo).ennreal_toReal

theorem geoMix_rate (ν : Measure I) (b : ℝ) :
    rate b (geoMix ν) = ∫ q, rate b (geo q) ∂ν := by
  have he (q) : ENNReal.ofReal (rate b (geo q)) = ∫⁻ t, ENNReal.ofReal (weight b t) ∂geo q :=
    ofReal_integral_eq_lintegral_ofReal
      (bounded_int (measurable_of_countable _) (weight_range b))
      (Eventually.of_forall fun t => (weight_range b t).1)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
    (fun q => (rate_range (geo q) b).1)) (meas_geo_rate b).aestronglyMeasurable]
  simp_rw [he]
  unfold rate geoMix
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
      (fun t => (weight_range b t).1)) (measurable_of_countable _).aestronglyMeasurable,
    Measure.lintegral_bind meas_geo.aemeasurable (measurable_of_countable _).aemeasurable]

theorem geo_comparison (ν : Measure I) [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b) :
    1/(2*√2) * retryRate b ν ≤ rate b (geoMix ν) ∧ rate b (geoMix ν) ≤ retryRate b ν := by
  have hi : Integrable (retryWeight b) ν := bounded_int (meas_retryWeight b) (retryWeight_range b)
  have hj : Integrable (fun q => rate b (geo q)) ν :=
    bounded_int (meas_geo_rate b) (fun q => rate_range (geo q) b)
  rw [geoMix_rate,retryRate,← integral_const_mul]
  exact ⟨integral_mono (hi.const_mul _) hj (geo_rate_lower hb),
    integral_mono hj hi (geo_rate_upper hb)⟩

theorem geo_mass (ν : Measure I) : mass none (geoMix ν) = ν.real {0} := by
  have he : latent none = ({0} : Set ℕ).indicator (fun _ => (1:ℝ)) := by
    funext t
    simp [latent,visible,Set.indicator_apply]
    split_ifs <;> first | rfl | omega
  rw [mass,he,integral_indicator_const 1 (measurableSet_singleton _),smul_eq_mul,mul_one,
    Measure.real,geoMix_never,Measure.real]

theorem retryRate_atom (ν : Measure I) [IsProbabilityMeasure ν] (b : ℝ) :
    ν.real {0} ≤ retryRate b ν := by
  have he : (∫ q, ({0} : Set I).indicator (fun _ => (1:ℝ)) q ∂ν) = ν.real {0} := by
    rw [integral_indicator_const 1 (measurableSet_singleton _),smul_eq_mul,mul_one]
  rw [← he]
  apply integral_mono ((integrable_const 1).indicator (measurableSet_singleton _))
    (bounded_int (meas_retryWeight b) (retryWeight_range b))
  intro q
  by_cases h : q = 0
  · simp [h]
  · simpa [h] using (retryWeight_range b q).1

theorem geo_upper (ν : Measure I) [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b) :
    rate b (geoMix ν) + mass none (geoMix ν) ≤ 2 * retryRate b ν := by
  rw [geo_mass,two_mul]
  exact add_le_add (geo_comparison ν hb).2 (retryRate_atom ν b)

end
end FirstBatch.V
