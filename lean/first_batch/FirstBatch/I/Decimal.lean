import FirstBatch.I.Parameters
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Complex.ExponentialBounds

/-! Outward rational enclosures for the size comparisons after (1). -/
namespace FirstBatch.I
open Phase6B.Volume Phase6B.Boolean Real
noncomputable section

theorem decimal_log :
    2.30258509 < log 10 ∧ log 10 < 2.30258510 := by
  have t : |(1:ℝ)/5| = (1:ℝ)/5 := abs_of_pos (by norm_num)
  have a := abs_le.mp (abs_log_sub_add_sum_range_le (x:=(1:ℝ)/5) (by rw [t]; norm_num) 14)
  rw [t] at a
  simp_rw [Finset.sum_range_succ] at a
  norm_num at a
  have b := log_div (show (8:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num)
  rw [show (8:ℝ)/10 = 4/5 by norm_num,show (8:ℝ) = 2^3 by norm_num,log_pow] at b
  push_cast at b
  constructor <;> linarith only [a,b,log_two_gt_d9,log_two_lt_d9]

theorem log_block :
    87.999999999999835 < logb 2 block ∧ logb 2 block < 87.999999999999837 ∧
      logb 2 block < 88 := by
  have p : 0 < (block:ℝ) := by norm_num [block]
  have s : 0 < Real.log 2 := by linarith [log_two_gt_d9]
  have lo := one_sub_inv_le_log_of_pos (x:=(block:ℝ)/2^88) (by positivity)
  have hi := log_le_sub_one_of_pos (x:=(block:ℝ)/2^88) (by positivity)
  rw [log_div p.ne' (by positivity),log_pow] at lo hi
  norm_num only [block,Nat.cast_ofNat] at lo hi ⊢
  unfold logb
  rw [lt_div_iff₀ s,div_lt_iff₀ s,div_lt_iff₀ s]
  constructor
  · linarith only [lo,log_two_gt_d9]
  · constructor <;> linarith only [hi,log_two_lt_d9]

set_option exponentiation.threshold 600 in
theorem log_lengths :
    148.70875 < logb 10 step ∧ logb 10 step < 148.70885 ∧
    149.00975 < logb 10 ((2*step+1 : ℕ) : ℝ) ∧
      logb 10 ((2*step+1 : ℕ) : ℝ) < 149.00985 := by
  have h (x : ℝ) (k : ℕ) (p : 0 < x)
      (low : -(1/10^10) < 1-(x/2^k)⁻¹) (high : x < 2^k) :
      ↑k * log 2 - 1/10^10 < log x ∧ log x < ↑k * log 2 := by
    have lo := one_sub_inv_le_log_of_pos (x:=x/2^k) (by positivity)
    have hi := log_lt_log p high
    rw [log_div p.ne' (by positivity),log_pow] at lo
    rw [log_pow] at hi
    exact ⟨by linarith,hi⟩
  have p := h step 494 (by norm_num [step,degreeN,side,block])
    (by norm_num [step,degreeN,side,block]) (by norm_num [step,degreeN,side,block])
  have q := h ((2*step+1:ℕ):ℝ) 495 (by norm_num [step,degreeN,side,block])
    (by norm_num [step,degreeN,side,block]) (by norm_num [step,degreeN,side,block])
  have s : 0 < log 10 := log_pos (by norm_num)
  unfold logb
  simp only [lt_div_iff₀ s,div_lt_iff₀ s]
  norm_num only [Nat.cast_ofNat] at p q
  constructor
  · linarith only [p,log_two_gt_d9,decimal_log]
  constructor
  · linarith only [p,log_two_lt_d9,decimal_log]
  constructor <;> linarith only [q,log_two_gt_d9,log_two_lt_d9,decimal_log]

#print axioms log_block
#print axioms log_lengths
end
end FirstBatch.I
