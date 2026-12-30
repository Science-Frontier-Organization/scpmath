import FirstBatch.I.FlatBounds
import Mathlib.Data.Complex.ExponentialBounds

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Phase6B.Volume FirstBatch.I

def kappa : ℝ := 1/(1024 * (block:ℝ))

theorem kappa_pos : 0 < kappa := by norm_num [kappa,block]
theorem kappa_lt : kappa < 1 := by norm_num [kappa,block]

theorem log_kappa :
    98 * Real.log 2 - 1/10^12 < Real.log kappa⁻¹ ∧
      Real.log kappa⁻¹ < 98 * Real.log 2 := by
  have pos := kappa_pos
  have e : 98 * Real.log 2 = Real.log ((2:ℝ)^98) := by rw [Real.log_pow]; norm_num
  rw [e]
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (x:= kappa⁻¹ / (2:ℝ)^98) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have g : -(1/10^12:ℝ) < 1 - (kappa⁻¹ / (2:ℝ)^98)⁻¹ := by norm_num [kappa,block]
    linarith
  · exact Real.log_lt_log (by positivity) (by norm_num [kappa,block])

theorem entropy_value :
    0.098085 < (block:ℝ) * (H₂ kappa + kappa) ∧
      (block:ℝ) * (H₂ kappa + kappa) < 0.098095 := by
  have h := Real.log_two_gt_d9
  have pos : 0 < Real.log 2 := by linarith
  have p := kappa_pos
  have q := sub_pos.mpr kappa_lt
  have u := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (inv_pos.mpr q)) q.le
  have l := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (inv_pos.mpr q)) q.le
  rw [inv_inv] at l
  rw [mul_sub, mul_inv_cancel₀ q.ne', mul_one,sub_sub_cancel] at u
  obtain ⟨a,b⟩ := log_kappa
  have lo := mul_lt_mul_of_pos_left a p
  have hi := mul_lt_mul_of_pos_left b p
  unfold H₂ Real.binEntropy
  rw [div_add' _ _ _ pos.ne', ←mul_div_assoc]
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos]
  norm_num only [kappa,block,Nat.cast_ofNat] at l u lo hi ⊢
  constructor
  · linarith only [lo,l,Real.log_two_lt_d9]
  · linarith only [hi,u,h]

theorem entropy_ok : H₂ kappa + kappa < 1 / (8 * (block:ℝ)) := by
  have p : 0 < (block:ℝ) := by norm_num [block]
  rw [lt_div_iff₀ (by positivity)]
  linarith only [entropy_value.2]

#print axioms entropy_value
#print axioms entropy_ok
end
end FirstBatch.VI
