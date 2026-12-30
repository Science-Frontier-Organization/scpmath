import FirstBatch.V.RealCounts

/-! # V, §5.1 — endpoint budgets for unbiasedness and the variance identity

The exchangeability calculation needs one completed round for (5.2)
and two for (5.3). Rewards may be unbounded. We transfer the corresponding
canonical results to the original variables and probability measure. -/

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Filter Realized
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℕ → Ω → ℝ} {M h : ℝ}

/-- Equation (5.2) needs only M ≥ h and an integrable reward. -/
theorem unbiased_realized
    (mx : ∀ i, Measurable (X i)) (mz : ∀ i, Measurable (Z i))
    (hi : iIndepFun (fun i ω => (X i ω,Z i ω)) P)
    (hd : ∀ i, IdentDistrib (fun ω => (X i ω,Z i ω)) (fun ω => (X 0 ω,Z 0 ω)) P P)
    (hx : ∀ᵐ ω ∂P, 1 ≤ X 0 ω ∧ X 0 ω ≤ h)
    (hz : Integrable (Z 0) P) (hh : h ≤ M) :
    Measurable (N X M) ∧ Measurable (W X Z M) ∧
    (∀ᵐ ω ∂P, IsGreatest {n | S X n ω ≤ M} (N X M ω) ∧ 1 ≤ N X M ω) ∧
    Integrable (W X Z M) P ∧ (∫ ω, W X Z M ω ∂P) = (∫ ω, Z 0 ω ∂P) := by
  obtain ⟨_,h₀⟩ := hx.exists
  have hm := zero_le_one.trans ((h₀.1.trans h₀.2).trans hh)
  obtain ⟨ν,hν,c,_,_,zlaw,nlaw,wlaw⟩ := pair_transfer mx mz hi hd hx hm
  have result := unbiased ν c hm hh measurable_snd (zlaw.integrable_snd hz)
  refine ⟨measurable_N mx hm,measurable_W mx mz hm,?_,wlaw.integrable_iff.mpr result.1,
    wlaw.integral_eq.trans (result.2.trans zlaw.integral_eq.symm)⟩
  filter_upwards [nlaw] with ω hw
  exact ⟨hw.2.1,(one_lower c hm hh _).trans_eq hw.1.symm⟩

/-- Equation (5.3) needs only M ≥ 2h and a square-integrable reward.
The count and the reward difference are observations from the same run. -/
theorem stopped_var_realized
    (mx : ∀ i, Measurable (X i)) (mz : ∀ i, Measurable (Z i))
    (hi : iIndepFun (fun i ω => (X i ω,Z i ω)) P)
    (hd : ∀ i, IdentDistrib (fun ω => (X i ω,Z i ω)) (fun ω => (X 0 ω,Z 0 ω)) P P)
    (hx : ∀ᵐ ω ∂P, 1 ≤ X 0 ω ∧ X 0 ω ≤ h)
    (hz : MemLp (Z 0) 2 P) (hh : 2*h ≤ M) :
    Measurable (N X M) ∧ Measurable (W X Z M) ∧
    (∀ᵐ ω ∂P, IsGreatest {n | S X n ω ≤ M} (N X M ω) ∧ 2 ≤ N X M ω) ∧
    MemLp (W X Z M) 2 P ∧
    Integrable (fun ω => (Z 0 ω - Z 1 ω)^2 / (2*N X M ω)) P ∧
    ProbabilityTheory.variance (W X Z M) P =
      (∫ ω, (Z 0 ω - Z 1 ω)^2 / (2*N X M ω) ∂P) := by
  obtain ⟨_,h₀⟩ := hx.exists
  have hm : 0 ≤ M := by linarith [h₀.1.trans h₀.2]
  obtain ⟨ν,hν,c,path,_,zlaw,nlaw,wlaw⟩ := pair_transfer mx mz hi hd hx hm
  have hz' := zlaw.memLp_snd hz
  let d (w : ℕ → ℝ × ℝ) := diff Prod.snd w / done (clip h) M w
  have md : Measurable d := by
    have mn := c.meas_done hm
    unfold d diff
    fun_prop
  have dlaw : IdentDistrib (fun ω => (Z 0 ω - Z 1 ω)^2 / (2*N X M ω)) d P (iid ν) := by
    apply pull path md
    filter_upwards [nlaw] with ω hw
    rw [hw.1,div_mul_eq_div_div]
    rfl
  have t := partition ν c hm (two_lower c hm hh)
    (fun n w => diff Prod.snd w / n) (fun n => (diff_int ν hz').div_const n)
  refine ⟨measurable_N mx hm,measurable_W mx mz hm,?_,
    wlaw.memLp_iff.mpr (stopped_lp ν c hm hz'),dlaw.integrable_iff.mpr t.1,?_⟩
  · filter_upwards [nlaw] with ω hw
    exact ⟨hw.2.1,(two_lower c hm hh _).trans_eq hw.1.symm⟩
  · rw [wlaw.variance_eq,ProbabilityTheory.variance_eq_integral wlaw.aemeasurable_snd,
      dlaw.integral_eq]
    exact stopped_var ν c hm hh measurable_snd hz'

#print axioms unbiased_realized
#print axioms stopped_var_realized

end
end FirstBatch.V
