import FirstBatch.IV.CoupledMoments

/-! # The expectation error directly from the terminal coupling -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV

noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {b : ℕ} {μ v : ℝ} {T : ℕ → Measure (Sample b × Ω)}

theorem UniformCouplings.terminal_mean (h : UniformCouplings b P A T)
    (a : Process P A volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(∫ ω, L (history ω) n ∂pointerLaw b) - m P A (clock b (n+1))| ≤ C * ell n^5 := by
  obtain ⟨C,hC,hg⟩ := h.2 1 le_rfl
  rw [ENNReal.ofReal_one] at hg
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨hT,hf,hs⟩ := h.1 n
  have hx : Integrable (fun ω => L (history ω) n) (pointerLaw b) :=
    adder_integrable b n (fun k => Real.log k)
  have hy : Integrable (fun ω => F A ω (clock b (n+1))) P := a.integrable_logZ le_rfl _
  obtain ⟨ix,ex⟩ := lift_integral hf hx
  obtain ⟨iy,ey⟩ := lift_integral hs hy
  have he := ell_pos n
  have ih := integral_abs_pow_of_norm (k := 1) (C := C * ell n ^ 5) (by decide)
    (discrepancy_ae a hs n) (by positivity) (by rw [Nat.cast_one]; exact (hg n).2)
  simp only [pow_one,abs_of_nonneg (discrepancy_nonneg b n A _)] at ih
  rw [m,← ex,← ey,← integral_sub ix iy]
  refine abs_integral_le_integral_abs.trans ((integral_mono (ix.sub iy).abs ih.1 ?_).trans ih.2)
  intro w
  exact le_prefixMax (fun i => |L (history w.1) i - F A w.2 (clock b (i+1))|) (le_refl n)

theorem UniformCouplings.mean_bound (h : UniformCouplings b P A T)
    (a : Process P A volume) (r : Rates P A μ v) (hb : 0 < b) (hμ : 0 ≤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(∫ ω, L (history ω) n ∂pointerLaw b) - drift b μ * Real.sqrt n| ≤
        C * ell n ^ 5 + 129 + drift b μ := by
  obtain ⟨C,hC,hg⟩ := h.terminal_mean a
  refine ⟨C,hC,fun n => ?_⟩
  have he := a.mean_sharp r (clock_pos hb (Nat.succ_pos n))
  refine (abs_sub_le _ (μ*clock b (n+1)) _).trans
    (add_le_add ?_ (terminal_shift hμ _ _))
  refine (abs_sub_le _ (m P A (clock b (n+1))) _).trans (add_le_add (hg n) ?_)
  rw [abs_sub_comm,abs_of_nonneg he.1]
  exact he.2

theorem UniformCouplings.mean_estimate (h : UniformCouplings b P A T)
    (a : Process P A volume) (r : Rates P A μ v) (hb : 0 < b) (hμ : 0 ≤ μ) :
    MeanEstimate b (drift b μ) := by
  obtain ⟨C,hC,hg⟩ := h.mean_bound a r hb hμ
  have hd : 0 ≤ drift b μ := mul_nonneg hμ (speed_nonneg _)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨(C + 129 + drift b μ) * (1+1/Real.log 2)^5,by positivity,fun n => ?_⟩
  refine (hg n).trans (le_trans (b := (C+129+drift b μ) * ell n ^ 5) ?_ ?_)
  · rw [add_mul,add_mul]
    have he := one_le_pow₀ (ell_ge n) (n := 5)
    exact add_le_add (add_le_add le_rfl (le_mul_of_one_le_right (by norm_num) he))
      (le_mul_of_one_le_right hd he)
  · rw [mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (ell_pos n).le
    change 1 + Real.log (n+2) ≤ _
    have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<2)
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [(one_le_div h₂).mpr h₁]

end
end FirstBatch.IV
