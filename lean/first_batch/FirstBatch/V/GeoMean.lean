import FirstBatch.V.Geo

/-! # Mean and truncated moments of the geometric law (8.5) -/

namespace FirstBatch.V
open MeasureTheory Real Filter Finset
open scoped unitInterval ENNReal
noncomputable section

variable {q : I} {b : ℝ}

/-- Real waiting time, with the encoded point at infinity restored. -/
def retryTime (t : ℕ) : ℝ≥0∞ := if t = 0 then ∞ else t

theorem retry_tail_sum (F : Measure ℕ) :
    (∫⁻ t, retryTime t ∂F) = ∑' k : ℕ, F {t | k+1 ≤ t ∨ t = 0} := by
  let A := fun k : ℕ => {t : ℕ | k+1 ≤ t ∨ t = 0}
  let g := fun k => (A k).indicator (1 : ℕ → ℝ≥0∞)
  have he (t : ℕ) : retryTime t = ∑' k, g k t := by
    by_cases ht : t = 0
    · subst t
      simp [retryTime,g,A,Set.indicator_apply,ENNReal.tsum_const_eq_top_of_ne_zero]
    have hs (k : ℕ) : g k t = if k < t then 1 else 0 := by
      simp [g,A,Set.indicator_apply,ht,Nat.succ_le_iff]
    rw [tsum_eq_sum (s := range t) (fun k hk => by
      rw [hs,if_neg (by simpa using hk)])]
    rw [sum_congr rfl (g := fun _ => 1) (fun k hk => (hs k).trans (if_pos (mem_range.mp hk)))]
    simp [retryTime,ht]
  simp_rw [he]
  rw [lintegral_tsum (f := g) (fun _ => (measurable_of_countable _).aemeasurable)]
  exact tsum_congr fun k => lintegral_indicator_one (Set.to_countable _).measurableSet

theorem geo_lintegral (hq : 0 < (q:ℝ)) :
    (∫⁻ t, retryTime t ∂geo q) = ENNReal.ofReal (1 / (q:ℝ)) := by
  have he (k : ℕ) : geo q {t | k+1 ≤ t ∨ t = 0} = ENNReal.ofReal ((1-(q:ℝ))^k) :=
    geo_tail q (Nat.succ_pos k)
  have ht := hasSum_geometric_of_lt_one (sub_nonneg.mpr q.2.2) (sub_lt_self 1 hq)
  rw [retry_tail_sum]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg (sub_nonneg.mpr q.2.2) k)
    ht.summable,ht.tsum_eq,sub_sub_cancel,one_div]

theorem geo_lintegral_zero : (∫⁻ t, retryTime t ∂geo 0) = ∞ := by
  simp [retryTime]

theorem geo_positive (hq : 0 < (q:ℝ)) : ∀ᵐ t ∂geo q, 0 < t := by
  rw [ae_iff, show {t : ℕ | ¬0 < t} = {0} by ext t; simp,geo_never,if_neg hq.ne']

theorem geo_lintegral_real (hq : 0 < (q:ℝ)) :
    (∫⁻ t, ENNReal.ofReal (t:ℝ) ∂geo q) = ENNReal.ofReal (1 / (q:ℝ)) := by
  rw [← geo_lintegral hq]
  apply lintegral_congr_ae
  filter_upwards [geo_positive hq] with t ht
  simp [retryTime,ht.ne']

theorem geo_integrable (hq : 0 < (q:ℝ)) : Integrable (fun t : ℕ => (t:ℝ)) (geo q) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun n => Nat.cast_nonneg n)),
    geo_lintegral_real hq]
  exact ENNReal.ofReal_lt_top

theorem geo_mean (hq : 0 < (q:ℝ)) : (∫ t, (t:ℝ) ∂geo q) = 1/(q:ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun n => Nat.cast_nonneg n))
    (measurable_of_countable _).aestronglyMeasurable,geo_lintegral_real hq,
    ENNReal.toReal_ofReal (by positivity)]

/-- Jensen's square inequality, allowing any integrable majorant for the square. -/
private theorem sq_average (μ : Measure ℕ) [IsProbabilityMeasure μ] {f g : ℕ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, f x ^ 2 ≤ g x) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, g x ∂μ := by
  let m := ∫ x, f x ∂μ
  have ht : ∀ᵐ x ∂μ, (2*m)*f x ≤ g x + m^2 := by
    filter_upwards [h] with x hx
    nlinarith [sq_nonneg (f x-m)]
  have hi := integral_mono_ae (hf.const_mul (2*m)) (hg.add (integrable_const (m^2))) ht
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add hg (integrable_const _),integral_const] at hi
  simp [Measure.real,m] at hi
  linarith

theorem geo_billed (hq : 0 < (q:ℝ)) (H : ℕ) :
    (∫ t, (billed t H : ℝ) ∂geo q) ≤ min (1 / (q:ℝ)) (H:ℝ) := by
  have hi : Integrable (fun t => (billed t H : ℝ)) (geo q) :=
    bounded_int (C := H) (measurable_of_countable _)
      (fun t => ⟨Nat.cast_nonneg _,by exact_mod_cast billed_le t H⟩)
  apply le_min
  · rw [← geo_mean hq]
    refine integral_mono_ae hi (geo_integrable hq) ?_
    filter_upwards [geo_positive hq] with t ht
    exact_mod_cast show billed t H ≤ t by unfold billed hit; split <;> omega
  · refine (integral_mono hi (integrable_const (H:ℝ))
      (fun t => Nat.cast_le.mpr (billed_le t H))).trans_eq ?_
    simp

theorem geo_half (hq : 0 < (q:ℝ)) (H : ℕ) :
    half H (geo q) ≤ √(∫ t, (billed t H : ℝ) ∂geo q) ∧
    √(∫ t, (billed t H : ℝ) ∂geo q) ≤ √(min (1 / (q:ℝ)) (H:ℝ)) := by
  refine ⟨?_,sqrt_le_sqrt (geo_billed hq H)⟩
  have hi : Integrable (fun t => (billed t H : ℝ)) (geo q) :=
    bounded_int (C := H) (measurable_of_countable _)
      (fun t => ⟨Nat.cast_nonneg _,by exact_mod_cast billed_le t H⟩)
  apply Real.le_sqrt_of_sq_le
  exact sq_average _ (bounded_int (measurable_of_countable _) (billed_root H)) hi
    (Eventually.of_forall (fun t => (sq_sqrt (Nat.cast_nonneg (billed t H))).le))

theorem geo_rate_upper (hb : 0 < b) (q : I) : rate b (geo q) ≤ retryWeight b q := by
  rcases q.2.1.eq_or_lt with h | hq
  · rw [show q = 0 from Subtype.ext h.symm,retryWeight_zero]
    exact (rate_range ..).2
  rw [retryWeight,if_neg hq.ne']
  refine le_min (rate_range ..).2 (le_of_sq_le_sq ?_ (by positivity))
  have hi := sq_average (geo q)
    (bounded_int (measurable_of_countable _) (weight_range b)) ((geo_integrable hq).div_const b)
    ((geo_positive hq).mono (fun _ ht => weight_sq hb ht))
  rw [integral_div,geo_mean hq] at hi
  refine hi.trans_eq ?_
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp
  ring

end
end FirstBatch.V
