import FirstBatch.IV.Dyadic
import FirstBatch.IV.GridStats
import Mathlib.Tactic.IntervalCases

/-! # Uniform rates for the mean and variance

A balanced induction with a square-root correction gives the initial
linear variance bound without using any concentration theorem.
-/

open Filter Topology

namespace FirstBatch.IV.Grid
noncomputable section

variable {M a b n : ℕ}

lemma sqrt_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 2*y) (hyx : y ≤ 2*x) :
    (5/4)*Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  have hp : (x+y)/3 ≤ Real.sqrt x * Real.sqrt y := by
    rw [← Real.sqrt_mul hx,Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxy hx, mul_le_mul_of_nonneg_left hyx hy]
  have hs : ((5/4)*Real.sqrt (x+y))^2 ≤ (Real.sqrt x + Real.sqrt y)^2 := by
    rw [mul_pow,Real.sq_sqrt (add_nonneg hx hy),add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
    linarith
  exact le_of_sq_le_sq hs (by positivity)

lemma sqrt_variance_le {x y : ℝ} (h : variance M a + variance M b ≤ 1000000 * (x+y)) :
    Real.sqrt (variance M a + variance M b) ≤ 1000 * Real.sqrt (x+y) := by
  have hn := (add_nonneg (var_nonneg M a) (var_nonneg M b)).trans h
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ x+y)]
  exact ⟨by positivity,by linarith⟩

lemma variance_step (hM : 0 < M) (h : 1 ≤ (a:ℝ)+b)
    (h₁ : variance M a + variance M b ≤ 1000000*((a:ℝ)+b)) :
    |variance M (a+b) - variance M a - variance M b| ≤ 50000 * Real.sqrt (a+b) := by
  have hs : 1 ≤ Real.sqrt ((a:ℝ)+b) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using h
  exact (var_error hM a b).trans (by linarith [sqrt_variance_le h₁])

theorem variance_barrier (hM : 0 < M) (n : ℕ) :
    variance M n ≤ 1000000*n - 500000*Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n
      · simp
      · norm_num
        linarith [var_one hM]
    let a := n / 2
    let b := n - a
    have hn : n = a+b := by omega
    have h₁ := ih a (by omega)
    have h₂ := ih b (by omega)
    have ha := Real.sqrt_nonneg (a:ℝ)
    have hb := Real.sqrt_nonneg (b:ℝ)
    have hg := sqrt_gap (by positivity : (0:ℝ) ≤ a) (by positivity : (0:ℝ) ≤ b)
      (by exact_mod_cast (show a ≤ 2*b by omega))
      (by exact_mod_cast (show b ≤ 2*a by omega))
    have he := (abs_le.mp (variance_step (a := a) (b := b) hM
      (by exact_mod_cast (show 1 ≤ a+b by omega)) (by linarith))).2
    rw [hn,Nat.cast_add]
    linarith [Real.sqrt_nonneg ((a:ℝ)+b)]

lemma variance_linear (hM : 0 < M) (n : ℕ) : variance M n ≤ 1000000*n := by
  linarith [variance_barrier hM n,Real.sqrt_nonneg (n:ℝ)]

lemma variance_error (hM : 0 < M) (a b : ℕ) :
    |variance M (a+b) - variance M a - variance M b| ≤ 50000 * Real.sqrt (a+b) := by
  by_cases h : 1 ≤ a+b
  · exact variance_step hM (by exact_mod_cast h)
      (by linarith [variance_linear hM a, variance_linear hM b])
  · simp [show a = 0 by omega,show b = 0 by omega]

/-- Statements of Lemma 3.2 for the mesh `1/M`, with uniform constants. -/
structure Rates (M : ℕ) (μ₀ v₀ : ℝ) : Prop where
  meanLimit : ∀ n, Tendsto (dilate (mean M) n) atTop (𝓝 (μ₀*n))
  varLimit : ∀ n, Tendsto (dilate (variance M) n) atTop (𝓝 (v₀*n))
  meanBound : ∀ n, |mean M n - μ₀*n| ≤ 387
  varBound : ∀ n, |variance M n - v₀*n| ≤ 150000 * Real.sqrt n

theorem rates_exist (hM : 0 < M) : ∃ μ₀ v₀, Rates M μ₀ v₀ := by
  obtain ⟨μ₀,hμ,hμ'⟩ := bounded_stability (by norm_num : (0:ℝ) ≤ 129) (mean_error hM)
  obtain ⟨v₀,hv,hv'⟩ := sqrt_stability (by norm_num : (0:ℝ) ≤ 50000) (variance_error hM)
  exact ⟨μ₀,v₀,hμ,hv,fun n => by linarith [hμ' n],fun n => by linarith [hv' n]⟩

namespace Rates

variable {μ₀ v₀ : ℝ} (h : Rates M μ₀ v₀)
include h

lemma mean_le (n : ℕ) : mean M n ≤ μ₀*n := by
  apply ge_of_tendsto (h.meanLimit n) ∘ Eventually.of_forall
  intro k
  induction k with
  | zero => simp [dilate]
  | succ k ih =>
    unfold dilate at *
    rw [le_div_iff₀ (by positivity)] at ih ⊢
    rw [pow_succ' (2:ℕ),mul_assoc,two_mul,pow_succ]
    linarith [mean_super M (2^k*n) (2^k*n)]

lemma mean_nonneg : 0 ≤ μ₀ := by
  simpa using (Grid.mean_nonneg M 1).trans (h.mean_le 1)

lemma var_nonneg : 0 ≤ v₀ := by
  have ht := h.varLimit 1
  simp only [Nat.cast_one,mul_one] at ht
  apply ge_of_tendsto ht ∘ Eventually.of_forall
  intro k
  exact div_nonneg (Grid.var_nonneg M _) (by positivity)

lemma var_le (hM : 0 < M) : v₀ ≤ 1000000 := by
  have ht := h.varLimit 1
  simp only [Nat.cast_one,mul_one] at ht
  apply le_of_tendsto ht ∘ Eventually.of_forall
  intro k
  unfold dilate
  rw [div_le_iff₀ (by positivity)]
  simpa using variance_linear hM (2^k)

end Rates
end
end FirstBatch.IV.Grid
