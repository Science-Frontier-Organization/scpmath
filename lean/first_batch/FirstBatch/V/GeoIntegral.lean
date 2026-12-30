import FirstBatch.V.GeoPower

/-! # Exact rate integral (8.15) and its two antiderivatives -/

namespace FirstBatch.V.PowerLaw
open MeasureTheory Real Set
open scoped unitInterval
noncomputable section

variable {ν : Measure I} [IsProbabilityMeasure ν] {β b₀ B : ℝ}

def integrand (B x : ℝ) := 1 / max 1 (√(B*x))

theorem continuous_integrand (B : ℝ) : Continuous (integrand B) := by
  unfold integrand
  exact continuous_const.div
    (continuous_const.max (continuous_const.mul continuous_id').sqrt)
    (fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left ..)).ne')

theorem integrand_eq (hB : 0 < B) (q : I) : integrand B q = retryWeight B q := by
  unfold integrand retryWeight
  rcases q.2.1.eq_or_lt with h | h
  · rw [if_pos h.symm,← h,mul_zero,sqrt_zero,max_eq_left zero_le_one,div_one]
  rw [if_neg h.ne']
  have hp : 0 < √(B*(q:ℝ)) := by positivity
  rcases le_total (√(B*(q:ℝ))) 1 with ht | ht
  · rw [max_eq_left ht,div_one,min_eq_left ((one_le_div hp).mpr ht)]
  · rw [max_eq_right ht,min_eq_right ((div_le_one hp).mpr ht)]

theorem integrand_one (hB : 0 < B) {x : ℝ} (hx : x ≤ 1/B) : integrand B x = 1 := by
  rw [integrand,max_eq_left,div_one]
  apply Real.sqrt_le_one.mpr
  rw [mul_comm]
  exact (le_div_iff₀ hB).mp hx

theorem integrand_tail (hB : 0 < B) {x : ℝ} (hx : 1/B ≤ x) :
    integrand B x = 1 / √(B*x) := by
  rw [integrand,max_eq_right]
  rw [Real.one_le_sqrt,mul_comm]
  exact (div_le_iff₀ hB).mp hx

variable (h : PowerLaw ν β b₀)
include h

theorem rate_integral (hB : 0 < B) :
    retryRate B ν = ∫ x in (0:ℝ)..b₀, density β b₀ x * integrand B x := by
  rw [← h.integral _ (continuous_integrand _).measurable]
  simp only [retryRate,integrand_eq hB]

theorem rate_one (hB : 0 < B) (hcut : b₀ ≤ 1/B) : retryRate B ν = 1 := by
  rw [h.rate_integral hB]
  have ht := h.density_cdf h.cutoff.le
  rw [div_self h.cutoff.ne',one_rpow] at ht
  refine Eq.trans (intervalIntegral.integral_congr ?_) ht
  intro x hx
  rw [uIcc_of_le h.cutoff.le] at hx
  dsimp only
  rw [integrand_one hB (hx.2.trans hcut),mul_one]

theorem eq815 (hB : 0 < B) (hcut : 1/B ≤ b₀) :
    retryRate B ν = ν.real {q | (q:ℝ) < 1/B} +
      ∫ x in (1/B)..b₀, (1 / √(B*x)) * (β * x^(β-1) / b₀^β) := by
  have ha : 0 < 1/B := by positivity
  have hi := (h.int_density b₀).mul_continuousOn (continuous_integrand B).continuousOn
  have hj := (h.int_density (1/B)).mul_continuousOn (continuous_integrand B).continuousOn
  rw [h.rate_integral hB,← intervalIntegral.integral_add_adjacent_intervals hj
    (hj.symm.trans hi),h.strict_cdf _ ⟨ha.le,hcut⟩,← h.density_cdf ha.le]
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha.le] at hx
    dsimp only
    rw [integrand_one hB hx.2,mul_one]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hcut] at hx
    dsimp only
    rw [integrand_tail hB hx.1,density]
    ring

theorem rate_split (hB : 0 < B) (hcut : 1/B ≤ b₀) :
    retryRate B ν = (1/B/b₀)^β +
      (β / (√B * b₀^β)) * ∫ x in (1/B)..b₀, x^(β-1/2-1) := by
  have ha : 0 < 1/B := by positivity
  rw [h.eq815 hB hcut,h.strict_cdf _ ⟨ha.le,hcut⟩,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hcut] at hx
  have hx' := ha.trans_le hx.1
  dsimp only
  rw [sub_right_comm β (1/2) 1,rpow_sub hx' (β-1) (1/2),sqrt_mul hB.le,sqrt_eq_rpow x]
  ring

theorem rate_noncritical (hB : 0 < B) (hcut : 1/B ≤ b₀) (hne : β ≠ 1/2) :
    retryRate B ν = (1/B/b₀)^β +
      β / (√B * b₀^β) * ((b₀^(β-1/2) - (1/B)^(β-1/2)) / (β-1/2)) := by
  have hz : (0:ℝ) ∉ uIcc (1/B) b₀ := by
    rw [uIcc_of_le hcut]
    exact fun hx => not_lt.mpr hx.1 (by positivity)
  rw [h.rate_split hB hcut,integral_rpow (Or.inr ⟨fun e => hne (by linarith),hz⟩),sub_add_cancel]

theorem rate_critical (hB : 0 < B) (hcut : 1/B ≤ b₀) (he : β = 1/2) :
    retryRate B ν = (1/B/b₀)^((1:ℝ)/2) + ((1:ℝ)/2) / (√B * b₀^((1:ℝ)/2)) * log (b₀*B) := by
  have hz : (0:ℝ) ∉ uIcc (1/B) b₀ := by
    rw [uIcc_of_le hcut]
    exact fun hx => not_lt.mpr hx.1 (by positivity)
  rw [h.rate_split hB hcut,he,sub_self,zero_sub]
  simp_rw [rpow_neg_one]
  rw [integral_inv hz,div_div_eq_mul_div,div_one]

end
end FirstBatch.V.PowerLaw
