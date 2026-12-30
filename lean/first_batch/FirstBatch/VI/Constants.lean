import Phase7B
import FirstBatch.VI.Overlap

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Phase6B.Volume Phase6B.Ports

/-! §6.1 and Appendix B. Decimal enclosures use strict inequalities
at the half units of the last places printed in the manuscript. -/

set_option exponentiation.threshold 512 in
theorem constants :
    block = 2^88-2^45 ∧ 2^503 < den ∧ den < 2^504 ∧
    1.90925 < (10:ℝ)^152 / den ∧ (10:ℝ)^152 / den < 1.90935 := by
  exact ⟨by decide +kernel,Results.constant_value.2.2.2.1,
    Results.constant_value.2.2.2.2,by norm_num [den,step,degreeN,side,block]⟩

def paperCutoff := ⌈((block:ℝ)+7)/7⌉₊

theorem cutoff_iff (u : ℕ) : paperCutoff ≤ u ↔ block+7 ≤ 7*u := by
  rw [paperCutoff,Nat.ceil_le,div_le_iff₀ (by norm_num : (0:ℝ)<7),mul_comm (u:ℝ)]
  norm_cast

theorem cutoff_size :
    4415 * 10^22 < paperCutoff ∧ paperCutoff < 4425 * 10^22 := by
  have h : ∀ u, paperCutoff ≤ u ↔ block + 7 ≤ 7*u := cutoff_iff
  constructor
  · rw [← not_le,h]; decide +kernel
  · rw [← Nat.le_sub_one_iff_lt (by decide : 0 < 4425 * 10^22),h]
    decide +kernel

theorem cutoff_input (n : ℕ) : paperCutoff ≤ units n ↔ step*paperCutoff + 1 ≤ n := by
  rw [units,Nat.le_div_iff_mul_le step_pos,Nat.mul_comm]
  have v : 0 < step * paperCutoff := Nat.mul_pos step_pos
    (lt_trans (by decide) cutoff_size.1)
  omega

theorem budget_ratio {n : ℕ} (h : 2 ≤ units n) :
    (quota n:ℝ) ≤ ((units n:ℝ)+1)/1024 ∧ ((units n:ℝ)+1)/1024 < (units n:ℝ)/16 := by
  have e : n/step ≤ (n-1+step)/step :=
    Nat.div_le_div_right (show n ≤ n-1+step by have := step_pos; omega)
  rw [Nat.add_div_right _ step_pos] at e
  have q : quota n * 1024 ≤ units n + 1 := by
    rw [← Nat.le_div_iff_mul_le (by decide : 0 < 1024)]
    apply le_trans _ (Nat.div_le_div_right e)
    simp only [quota,den,Nat.div_div_eq_div_mul,mul_comm step,le_refl]
  have t : (quota n:ℝ) * 1024 ≤ (units n:ℝ) + 1 := by exact_mod_cast q
  have r : (2:ℝ) ≤ units n := by exact_mod_cast h
  constructor <;> linarith only [t,r]

#print axioms constants
#print axioms cutoff_input
#print axioms budget_ratio
end
end FirstBatch.VI
