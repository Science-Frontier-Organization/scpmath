import FirstBatch.V.GeoIntegral
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # First column of Table 8.1

Exact evaluation gives explicit two-sided bounds and all three asymptotic
orders. Budgets may be arbitrary positive reals tending to infinity. -/

namespace FirstBatch.V.PowerLaw
open MeasureTheory Real Asymptotics Filter
open scoped unitInterval
noncomputable section

variable {ν : Measure I} [IsProbabilityMeasure ν] {β b₀ B : ℝ}

private theorem theta_of_bounds {f g : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, 0 ≤ g n ∧ c*g n ≤ f n ∧ f n ≤ C*g n) :
    f =Θ[atTop] g := by
  constructor
  · refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [h] with n hn
    have h₀ := (mul_nonneg hc.le hn.1).trans hn.2.1
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₀,abs_of_nonneg hn.1]
    exact hn.2.2
  · refine isBigO_iff.mpr ⟨c⁻¹,?_⟩
    filter_upwards [h] with n hn
    have h₀ := (mul_nonneg hc.le hn.1).trans hn.2.1
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₀,abs_of_nonneg hn.1]
    exact (le_inv_mul_iff₀ hc).mpr hn.2.1

private theorem base (hB : 0 < B) (hb : 0 < b₀) (a : ℝ) :
    (1/B/b₀)^a = (B*b₀)^(-a) := by
  rw [div_div,one_div,inv_rpow (mul_pos hB hb).le,rpow_neg (mul_pos hB hb).le]

private theorem first_term (hB : 0 < B) (hb : 0 < b₀) (a : ℝ) :
    b₀^(a-1/2) / (√B * b₀^a) = (B*b₀)^(-(1/2:ℝ)) := by
  rw [rpow_sub hb,sqrt_eq_rpow,rpow_neg (mul_pos hB hb).le,mul_rpow hB.le hb.le]
  field_simp
  ring

private theorem second_term (hB : 0 < B) (hb : 0 < b₀) (a : ℝ) :
    (1/B)^(a-1/2) / (√B * b₀^a) = (B*b₀)^(-a) := by
  rw [rpow_sub (by positivity : 0 < 1/B),one_div B,inv_rpow hB.le,inv_rpow hB.le,
    sqrt_eq_rpow,rpow_neg (mul_pos hB hb).le,mul_rpow hB.le hb.le]
  field_simp
  ring

private theorem one_le_product (hB : 0 < B) (hcut : 1/B ≤ b₀) : 1 ≤ B*b₀ := by
  rw [mul_comm]
  exact (div_le_iff₀ hB).mp hcut

variable (h : PowerLaw ν β b₀)
include h

theorem rate_formula (hB : 0 < B) (hcut : 1/B ≤ b₀) (hne : β ≠ 1/2) :
    retryRate B ν = (β * (B*b₀)^(-(1/2:ℝ)) - (1/2)*(B*b₀)^(-β)) / (β-1/2) := by
  rw [h.rate_noncritical hB hcut hne,base hB h.cutoff,
    ← first_term hB h.cutoff β,← second_term hB h.cutoff β]
  have hn : β-1/2 ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hn,add_mul,mul_assoc (β / _),div_mul_cancel₀ _ hn]
  ring

theorem critical_formula (hB : 0 < B) (hcut : 1/B ≤ b₀) (he : β = 1/2) :
    retryRate B ν = (1 + (1/2) * log (b₀*B)) * (B*b₀)^(-(1/2:ℝ)) := by
  rw [h.rate_critical hB hcut he,base hB h.cutoff,sqrt_eq_rpow,
    rpow_neg (mul_pos hB h.cutoff).le,mul_rpow hB.le h.cutoff.le]
  ring

theorem bounds_low (hB : 0 < B) (hcut : 1/B ≤ b₀) (hl : β < 1/2) :
    (B*b₀)^(-β) ≤ retryRate B ν ∧
    retryRate B ν ≤ ((1/2)/(1/2-β)) * (B*b₀)^(-β) := by
  rw [h.rate_formula hB hcut hl.ne]
  have he : (B*b₀)^(-(1/2:ℝ)) ≤ (B*b₀)^(-β) :=
    rpow_le_rpow_of_exponent_le (one_le_product hB hcut) (by linarith)
  have hp := mul_le_mul_of_nonneg_left he h.exponent.le
  have h₀ := mul_pos h.exponent (rpow_pos_of_pos (mul_pos hB h.cutoff) (-(1/2:ℝ)))
  constructor
  · rw [le_div_iff_of_neg (sub_neg.mpr hl)]
    linarith only [hp]
  · rw [div_le_iff_of_neg (sub_neg.mpr hl),mul_right_comm ((1/2:ℝ)/(1/2-β))]
    have hi : (1/2:ℝ)/(1/2-β) * (β-1/2) = -(1/2) := by
      rw [show β-1/2 = -(1/2-β) by ring,mul_neg,div_mul_cancel₀ _ (sub_pos.mpr hl).ne']
    rw [hi]
    linarith only [h₀]

theorem bounds_high (hB : 0 < B) (hcut : 1/B ≤ b₀) (hh : 1/2 < β) :
    (B*b₀)^(-(1/2:ℝ)) ≤ retryRate B ν ∧
    retryRate B ν ≤ (β/(β-1/2)) * (B*b₀)^(-(1/2:ℝ)) := by
  rw [h.rate_formula hB hcut hh.ne']
  have he : (B*b₀)^(-β) ≤ (B*b₀)^(-(1/2:ℝ)) :=
    rpow_le_rpow_of_exponent_le (one_le_product hB hcut) (by linarith)
  constructor
  · rw [le_div_iff₀ (sub_pos.mpr hh)]
    linarith only [he]
  · rw [div_le_iff₀ (sub_pos.mpr hh),mul_right_comm (β/(β-1/2)),
      div_mul_cancel₀ _ (sub_pos.mpr hh).ne']
    exact sub_le_self _ (mul_nonneg (by norm_num) (rpow_nonneg (mul_pos hB h.cutoff).le _))

omit [IsProbabilityMeasure ν] in
theorem eventually_active : ∀ᶠ n : ℝ in atTop, 0 < n ∧ 1/n ≤ b₀ := by
  filter_upwards [eventually_gt_atTop (1/b₀)] with n hn
  have hb := h.cutoff
  have hp := lt_trans (by positivity : 0 < 1/b₀) hn
  exact ⟨hp,(div_le_iff₀ hp).mpr (by rw [mul_comm]; exact (div_le_iff₀ hb).mp hn.le)⟩

theorem order_low (hl : β < 1/2) :
    (fun n : ℝ => retryRate n ν) =Θ[atTop] (fun n => n^(-β)) := by
  have hb := h.cutoff
  refine theta_of_bounds (c := b₀^(-β)) (C := (1/2)/(1/2-β)*b₀^(-β))
    (by positivity) ?_
  filter_upwards [h.eventually_active] with n hn
  have hx := h.bounds_low hn.1 hn.2 hl
  rw [mul_rpow hn.1.le hb.le,mul_comm ((n:ℝ)^(-β)),← mul_assoc] at hx
  exact ⟨rpow_nonneg hn.1.le _,hx⟩

theorem order_high (hh : 1/2 < β) :
    (fun n : ℝ => retryRate n ν) =Θ[atTop] (fun n => 1/√n) := by
  have hb := h.cutoff
  refine theta_of_bounds (c := b₀^(-(1/2:ℝ))) (C := β/(β-1/2)*b₀^(-(1/2:ℝ)))
    (by positivity) ?_
  filter_upwards [h.eventually_active] with n hn
  have hx := h.bounds_high hn.1 hn.2 hh
  rw [mul_rpow hn.1.le hb.le,mul_comm ((n:ℝ)^(-(1/2:ℝ))),← mul_assoc,
    rpow_neg hn.1.le,← sqrt_eq_rpow] at hx
  rw [one_div]
  exact ⟨inv_nonneg.mpr (sqrt_nonneg n),hx⟩

theorem order_critical (he : β = 1/2) :
    (fun n : ℝ => retryRate n ν) =Θ[atTop] (fun n => log n/√n) := by
  have hb := h.cutoff
  refine theta_of_bounds (c := (1/4)*b₀^(-(1/2:ℝ))) (C := b₀^(-(1/2:ℝ)))
    (by positivity) ?_
  have ht := Real.tendsto_log_atTop
  filter_upwards [h.eventually_active,ht.eventually (eventually_ge_atTop
    (4+2*|log b₀|))] with n hn hl
  change 4+2*|log b₀| ≤ log (n:ℝ) at hl
  have h₀ : 0 ≤ log (n:ℝ) := by linarith [abs_nonneg (log b₀)]
  have hp : 0 ≤ (n:ℝ)^(-(1/2:ℝ)) * b₀^(-(1/2:ℝ)) :=
    mul_nonneg (rpow_nonneg hn.1.le _) (rpow_nonneg hb.le _)
  have hl' : (1/4)*log (n:ℝ) ≤ 1+1/2*log (b₀*n) := by
    rw [log_mul hb.ne' hn.1.ne']
    linarith [neg_le_abs (log b₀)]
  have hu' : 1+1/2*log (b₀*n) ≤ log (n:ℝ) := by
    rw [log_mul hb.ne' hn.1.ne']
    linarith [le_abs_self (log b₀)]
  have hv : log (n:ℝ) / √(n:ℝ) = log (n:ℝ) * (n:ℝ)^(-(1/2:ℝ)) := by
    rw [rpow_neg hn.1.le,← sqrt_eq_rpow,div_eq_mul_inv]
  rw [hv,h.critical_formula hn.1 hn.2 he,mul_rpow hn.1.le hb.le]
  exact ⟨mul_nonneg h₀ (rpow_nonneg hn.1.le _),
    by nlinarith only [mul_le_mul_of_nonneg_right hl' hp],
    by nlinarith only [mul_le_mul_of_nonneg_right hu' hp]⟩

end
end FirstBatch.V.PowerLaw
