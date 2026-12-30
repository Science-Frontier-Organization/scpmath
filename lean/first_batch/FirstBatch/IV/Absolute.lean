import FirstBatch.IV.Compare
import FirstBatch.IV.Strict

/-! # Absolute rate constants

Comparison through the common product mesh makes the slopes Cauchy.
The resulting constants control every grid at resolution `M ≥ n³`
with the same error orders as at fixed spacing, uniformly in `n`.
-/

open Filter Topology

namespace FirstBatch.IV.Grid
noncomputable section

variable {M L n : ℕ}

lemma mesh_means (hM : 0 < M) (hL : 0 < L) (hm : n^3 ≤ M) (hl : n^3 ≤ L) :
    |mean M n - mean L n| ≤ 150 := by
  have h₁ := mean_refine hL hM hm
  have h₂ := mean_refine hM hL hl
  rw [mul_comm L M] at h₂
  linarith [abs_sub_le (mean M n) (mean (M*L) n) (mean L n),abs_sub_comm (mean M n) (mean (M*L) n)]

lemma mesh_variances (hM : 0 < M) (hL : 0 < L) (hm : n^3 ≤ M) (hl : n^3 ≤ L)
    (hn : 0 < n) : |variance M n - variance L n| ≤ 312000 * Real.sqrt n := by
  have h₁ := variance_refine hL hM hm
  have h₂ := variance_refine hM hL hl
  rw [mul_comm L M] at h₂
  have h₃ : 1 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast hn
  linarith [abs_sub_le (variance M n) (variance (M*L) n) (variance L n),
    abs_sub_comm (variance M n) (variance (M*L) n)]

lemma slope_cauchy {X : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (he : ∀ n : ℕ, 0 < n → ∀ M : ℕ, n^3 ≤ M → ∀ L : ℕ, n^3 ≤ L →
      |X M * n - X L * n| ≤ C * Real.sqrt n) : CauchySeq X := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (C / ε)
  have hk' := (div_pos hc hε).trans hk
  have hn : 0 < k := by exact_mod_cast hk'
  refine ⟨(k^2)^3,fun M hM L hL => ?_⟩
  have h := he (k^2) (by positivity) M hM L hL
  rw [Nat.cast_pow, Real.sqrt_sq hk'.le,← sub_mul,abs_mul,abs_of_pos (sq_pos_of_pos hk')] at h
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (k:ℝ))
  refine h.trans_lt ?_
  have h₁ := (div_lt_iff₀ hε).mp hk
  nlinarith [mul_lt_mul_of_pos_right h₁ hk']

/-- The coefficients used in the limiting process are independent of all
pointer parameters. In particular, `b` does not occur here. -/
structure Absolute (μ₀ v₀ : ℝ) : Prop where
  meanLow : Real.log 2 / 4 ≤ μ₀
  meanHigh : μ₀ ≤ 1-margin
  varLow : margin ≤ v₀
  varHigh : v₀ ≤ 1000000
  meanApprox : ∀ n M : ℕ, 0 < M → n^3 ≤ M → |mean M n - μ₀*n| ≤ 537
  varApprox : ∀ n M : ℕ, 0 < M → n^3 ≤ M →
    |variance M n - v₀*n| ≤ 462000 * Real.sqrt n

lemma Absolute.strict {μ₀ v₀ : ℝ} (h : Absolute μ₀ v₀) :
    0 < μ₀ ∧ μ₀ < 1 ∧ 0 < v₀ := by
  have h' := Real.log_pos (show (1:ℝ)<2 by norm_num)
  exact ⟨by linarith [h.meanLow], by linarith [h.meanHigh,margin_pos],margin_pos.trans_le h.varLow⟩

theorem absolute_rates :
    ∃ μ₀ v₀ : ℝ, Absolute μ₀ v₀ ∧
      ∃ α β : ℕ → ℝ, (∀ M, 0 < M → Rates M (α M) (β M)) ∧
        Tendsto α atTop (𝓝 μ₀) ∧ Tendsto β atTop (𝓝 v₀) := by
  have h : ∀ M : ℕ, ∃ α β, 0 < M → Rates M α β := by
    intro M
    by_cases hM : 0 < M
    · obtain ⟨a,b,hab⟩ := rates_exist hM
      exact ⟨a,b,fun _ => hab⟩
    · exact ⟨0,0,fun h' => (hM h').elim⟩
  choose α β hr using h
  have hm : CauchySeq α := by
    apply slope_cauchy (by norm_num : (0:ℝ) < 924)
    intro n hn M hm L hl
    have hM : 0 < M := (by positivity : 0 < n^3).trans_le hm
    have hL : 0 < L := (by positivity : 0 < n^3).trans_le hl
    have h₁ := abs_le.mp ((hr M hM).meanBound n)
    have h₂ := abs_le.mp ((hr L hL).meanBound n)
    have h₃ := abs_le.mp (mesh_means hM hL hm hl)
    have h₄ : 1 ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
      exact_mod_cast hn
    rw [abs_le]
    constructor <;> linarith
  have hv : CauchySeq β := by
    apply slope_cauchy (by norm_num : (0:ℝ) < 612000)
    intro n hn M hm L hl
    have hM : 0 < M := (by positivity : 0 < n^3).trans_le hm
    have hL : 0 < L := (by positivity : 0 < n^3).trans_le hl
    have h₁ := abs_le.mp ((hr M hM).varBound n)
    have h₂ := abs_le.mp ((hr L hL).varBound n)
    have h₃ := abs_le.mp (mesh_variances hM hL hm hl hn)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨μ₀,hμ⟩ := cauchySeq_tendsto_of_complete hm
  obtain ⟨v₀,hv'⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨μ₀,v₀,?_,α,β,hr,hμ,hv'⟩
  refine ⟨ge_of_tendsto hμ ?_, le_of_tendsto hμ ?_,ge_of_tendsto hv' ?_,
    le_of_tendsto hv' ?_,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with M hM using (hr M hM).mean_lower hM
  · filter_upwards [eventually_gt_atTop 0] with M hM using (hr M hM).mean_upper hM
  · filter_upwards [eventually_gt_atTop 0] with M hM using (hr M hM).var_lower hM
  · filter_upwards [eventually_gt_atTop 0] with M hM using (hr M hM).var_le hM
  · intro n M hM hm'
    refine le_of_tendsto ((hμ.mul_const (n:ℝ)).const_sub (mean M n)).abs ?_
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (n^3)] with L hL hl
    have h₁ := mesh_means hM hL hm' hl
    have h₂ := (hr L hL).meanBound n
    exact (abs_sub_le _ (mean L n) _).trans (by linarith)
  · intro n M hM hm'
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    refine le_of_tendsto ((hv'.mul_const (n:ℝ)).const_sub (variance M n)).abs ?_
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (n^3)] with L hL hl
    have h₁ := mesh_variances hM hL hm' hl (Nat.pos_of_ne_zero hn)
    have h₂ := (hr L hL).varBound n
    exact (abs_sub_le _ (variance L n) _).trans (by linarith)

theorem absolute_exist : ∃ μ₀ v₀, Absolute μ₀ v₀ := by
  obtain ⟨μ₀,v₀,h,_⟩ := absolute_rates
  exact ⟨μ₀,v₀,h⟩

end
end FirstBatch.IV.Grid
