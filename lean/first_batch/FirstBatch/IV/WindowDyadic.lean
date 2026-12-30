import FirstBatch.IV.WindowVariance

/-! # Summing the dyadic errors on the continuous process

The direct argument on disjoint real windows improves both constants
in (3.14). Existence and uniqueness of the two rates were already
obtained by the finite-mesh argument.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {μ v t : ℝ}

lemma Process.dyadic_mean (h : Process P A volume) (ht : 0 ≤ t) (j : ℕ) :
    m P A t ≤ m P A (2^j*t)/2^j ∧ m P A (2^j*t)/2^j ≤ m P A t + 129 := by
  have he : 2^j*m P A t ≤ m P A (2^j*t) ∧ m P A (2^j*t)+129 ≤ 2^j*(m P A t+129) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp : 0 ≤ 2^j*t := by positivity
      have hx := h.mean_superadditive hp hp
      rw [pow_succ,show 2^j*2*t = 2^j*t+2^j*t by ring]
      constructor <;> linarith [ih.1,ih.2,hx.1,hx.2]
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [he.1,he.2]

theorem Process.mean_sharp (h : Process P A volume) (hr : Rates P A μ v) (ht : 0 < t) :
    0 ≤ μ*t - m P A t ∧ μ*t - m P A t ≤ 129 := by
  have he := (hr.equation316 ht).1
  have hl := ge_of_tendsto he (Eventually.of_forall fun j => (h.dyadic_mean ht.le j).1)
  have hu := le_of_tendsto he (Eventually.of_forall fun j => (h.dyadic_mean ht.le j).2)
  exact ⟨sub_nonneg.mpr hl,by linarith⟩

lemma Process.dyadic_variance (h : Process P A volume) (ht : 1 ≤ t) (j : ℕ) :
    |V P A (2^j*t)/2^j - V P A t| ≤ 21000*Real.sqrt t := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero,one_mul,div_one,sub_self,abs_zero]
    positivity
  | succ j ih =>
    have ht' := zero_le_one.trans ht
    have h₁ := ih (t := 2*t) (by linarith)
    have h₂ := h.equation324 ht' ht'
    have hu : Real.sqrt (2*t) ≤ (3/2)*Real.sqrt t := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt ht']
      exact ⟨by positivity,by linarith⟩
    have hv : Real.sqrt (2*t+1) ≤ 2*Real.sqrt t := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt ht']
      exact ⟨by positivity,by linarith⟩
    rw [← two_mul] at h₂
    rw [pow_succ,mul_assoc,← div_div]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,Real.sqrt_nonneg t]

theorem Process.variance_sharp (h : Process P A volume) (hr : Rates P A μ v) (ht : 1 ≤ t) :
    |V P A t - v*t| ≤ 21000 * Real.sqrt t := by
  rw [abs_sub_comm]
  exact le_of_tendsto (((hr.equation316 (zero_lt_one.trans_le ht)).2.sub_const _).abs)
    (Eventually.of_forall fun j => h.dyadic_variance ht j)

end
end FirstBatch.IV.Poisson
