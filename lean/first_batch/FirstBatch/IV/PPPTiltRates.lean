import FirstBatch.IV.PPPTilt
import FirstBatch.IV.ContinuousRates

/-! # Strict constants proved directly from the continuous Poisson process -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Real Filter Topology
noncomputable section

lemma bracket_asymptotic {s : ℝ} (hs : 0 ≤ s) :
    |bracket s - d₁*s + s^2/2| ≤ s^3 := by
  let R := fun x => bracket x - d₁*x + x^2/2
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt R (x-Real.log (1+x)) x := by
    have hp : 0 < 1+x := by positivity
    have h₁ := (hasDerivAt_id' x).const_add (1:ℝ)
    have h₂ := (hasDerivAt_id' x).const_mul d₁
    have h₃ := (((h₂.sub (h₁.mul (h₁.log hp.ne'))).add (hasDerivAt_id' x)).sub h₂).add
      (((hasDerivAt_id' x).pow 2).div_const 2)
    convert h₃ using 1
    dsimp
    field_simp
    ring
  rcases hs.eq_or_lt with rfl | hs
  · simp [bracket]
  have hc : ContinuousOn R (Set.Icc 0 s) := fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope R (fun x => x-Real.log (1+x)) hs hc
    (fun x hx => hd x hx.1.le)
  have hp : 0 < 1+c := by linarith [hc.1]
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv,← one_div] at h₂
  have hl : c/(1+c) ≤ Real.log (1+c) := by
    rw [show c/(1+c) = 1-1/(1+c) by field_simp]
    linarith
  have hu : c-Real.log (1+c) ≤ s^2 := by
    have hj : c-Real.log (1+c) ≤ c^2/(1+c) := by
      rw [show c^2/(1+c) = c-c/(1+c) by field_simp; ring]
      linarith
    exact hj.trans ((div_le_self (sq_nonneg c) (by linarith [hc.1])).trans
      (pow_le_pow_left₀ hc.1.le hc.2.le 2))
  rw [show R 0 = 0 by simp [R,bracket],sub_zero,sub_zero,eq_div_iff hs.ne'] at he
  change |R s| ≤ _
  rw [← he,abs_of_nonneg (mul_nonneg (by linarith) hs.le),pow_succ]
  exact mul_le_mul_of_nonneg_right hu hs.le

lemma one_minus_ratio (a : ℝ) : Tendsto (fun T : ℝ => 1-a/T) atTop (𝓝 1) := by
  have ht : Tendsto (fun T : ℝ => a/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa using ht.const_sub 1

lemma strip_ratio : Tendsto (fun T : ℝ => volume.real (strip T) / T) atTop (𝓝 1) := by
  apply (one_minus_ratio (1/2)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  rw [strip_area_real hT,sub_div,div_self (by linarith)]

lemma log_cosh_ratio : Tendsto (fun T : ℝ => Real.log (Real.cosh T) / T) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (one_minus_ratio (Real.log 2))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    have hl : T-Real.log 2 ≤ Real.log (Real.cosh T) := by
      rw [Real.le_log_iff_exp_le (Real.cosh_pos _),exp_sub,exp_log (by norm_num),Real.cosh_eq]
      linarith [exp_pos (-T)]
    simpa only [sub_div,div_self ht.ne'] using div_le_div_of_nonneg_right hl ht.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [div_le_iff₀ ht,one_mul,Real.log_le_iff_le_exp (Real.cosh_pos _),Real.cosh_eq]
    linarith [exp_le_exp.mpr (show -T ≤ T by linarith)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {μ v s : ℝ}

theorem variance_rate_lower (h : Process P A volume) (r : Rates P A μ v) : d₀^2 ≤ v := by
  have hf : Tendsto (fun T : ℝ => d₀^2 * (volume.real (strip T) / T)) atTop (𝓝 (d₀^2)) := by
    simpa using strip_ratio.const_mul (d₀^2)
  refine le_of_tendsto_of_tendsto hf r.2 ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  rw [← mul_div_assoc,strip_area_real hT]
  exact div_le_div_of_nonneg_right (variance_lower h hT) (by linarith)

theorem mean_rate_upper (h : Process P A volume) (r : Rates P A μ v)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : μ ≤ 1 - bracket s := by
  have hh : μ + bracket s * 1 ≤ 1 := by
    refine le_of_tendsto_of_tendsto (r.1.add (strip_ratio.const_mul (bracket s))) log_cosh_ratio ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (eq345 h ht.le hs hs') ht.le
  linarith

/-- Lemma 3.3. Only the two limiting identities are used for the rates. -/
theorem strict (h : Process P A volume) (r : Rates P A μ v) : 0 < v ∧ μ < 1 :=
  ⟨(pow_pos d₀_pos 2).trans_le (variance_rate_lower h r),
    (mean_rate_upper h r ε₀_pos.le ε₀_le).trans_lt (sub_lt_self _ bracket_pos)⟩

end
end FirstBatch.IV.Poisson.AddOne
