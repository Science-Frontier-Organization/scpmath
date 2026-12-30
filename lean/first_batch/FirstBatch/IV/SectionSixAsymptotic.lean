import FirstBatch.IV.SectionSixGap

/-! # Direct variance asymptotics from the coupling, without passage to endpoint moments -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {b n : ℕ} {μ v : ℝ} {T : ℕ → Measure (Sample b × Ω)}
open Comparison

lemma log_growth :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ Real.log n ^ 5 ∧ Real.log n ^ 5 ≤ fourthRoot n := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop 1),
    (log_pow_small 5).eventually (gt_mem_nhds zero_lt_one)] with n hn hu hv
  have he : 0 < fourthRoot n := fourthRoot_pos (by exact_mod_cast (show 0 < n by omega))
  exact ⟨hn,one_le_pow₀ hu,((div_lt_one he).mp hv).le⟩

lemma Comparison.combine {x y u v C D E a b : ℝ}
    (hx : |x-y| ≤ C*(a*b+b^2)) (hy : |y-u| ≤ D*a) (hu : |u-v| ≤ E)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ E) (h₁ : 1 ≤ b) (h₂ : b ≤ a) :
    |x-v| ≤ (2*C+D+E)*(a*b) := by
  have hb : 0 ≤ b := zero_le_one.trans h₁
  have ha : 0 ≤ a := hb.trans h₂
  have ht : a ≤ a*b := le_mul_of_one_le_right ha h₁
  have h₃ : b^2 ≤ a*b := by rw [sq]; exact mul_le_mul_of_nonneg_right h₂ hb
  have h₄ : 1 ≤ a*b := (h₁.trans h₂).trans ht
  have h₅ := (abs_sub_le x y v).trans (add_le_add hx
    ((abs_sub_le y u v).trans (add_le_add hy hu)))
  linarith [mul_le_mul_of_nonneg_left ht hd,mul_le_mul_of_nonneg_left h₃ hc,
    mul_le_mul_of_nonneg_left h₄ he]

/-- The squared polylogarithm in (6.22) is eventually dominated by the
mixed term. This also controls the shift from n+1 to n in (6.23). -/
theorem UniformCouplings.raw_variance_error (h : UniformCouplings b P A T)
    (p : Process P A volume) (r : Rates P A μ v) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |rawVar b n - volatility b v ^ 2 * Real.sqrt n| ≤
        C * (fourthRoot n * Real.log n ^ 5) := by
  obtain ⟨C,hC,hg⟩ := h.equation622_bound p hb
  have hv := (p.lemma33 r).2.2
  have hd := (drift_pos hb hv).le
  have hf := factor_nonneg b
  refine ⟨2*C + 21000*factor b + drift b v,by positivity,?_⟩
  filter_upwards [log_growth] with n hn
  have h₁ := hg n hn.1
  rw [show 10 = 5*2 by decide,pow_mul] at h₁
  have h₂ := p.equation623_bound r hb (show 0 < n by omega)
  rw [←clock_center] at h₂
  have e : volatility b v ^ 2 = drift b v := by rw [volatility_sq b hv.le,drift_eq]
  rw [e]
  exact Comparison.combine h₁ (h₂.1.trans h₂.2) (terminal_shift hv.le b n)
    hC (by positivity) hd hn.2.1 hn.2.2

theorem UniformCouplings.equation624 (h : UniformCouplings b P A T)
    (p : Process P A volume) (r : Rates P A μ v) (hb : 0 < b) :
    Tendsto (fun n : ℕ => rawVar b n / (volatility b v ^ 2 * Real.sqrt n)) atTop (𝓝 1) := by
  obtain ⟨C,hC,hg⟩ := h.raw_variance_error p r hb
  have hv := volatility_pos hb (p.lemma33 r).2.2
  have ht := (log_pow_small 5).const_mul (C / volatility b v ^ 2)
  rw [mul_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,hg,ht.eventually (gt_mem_nhds hε)] with n hn hx he
  have hr : 0 < fourthRoot n := fourthRoot_pos (by positivity)
  have hd : 0 < volatility b v ^ 2 * Real.sqrt n := by positivity
  rw [Real.dist_eq,div_sub_one hd.ne',abs_div,abs_of_pos hd]
  refine (div_le_div_of_nonneg_right hx hd.le).trans_lt ?_
  rw [← fourthRoot_sq (Nat.cast_nonneg n)]
  refine lt_of_eq_of_lt ?_ he
  field_simp
  ring

end
end FirstBatch.IV
