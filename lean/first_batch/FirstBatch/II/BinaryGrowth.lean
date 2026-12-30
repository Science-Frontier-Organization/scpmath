import FirstBatch.II.Binary
import FirstBatch.II.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The binary leading constant. -/

namespace FirstBatch.II
open Filter Topology

theorem div_ratio (d : ℕ) :
    Tendsto (fun n : ℕ => ((n/d : ℕ) : ℝ) / n) atTop (𝓝 (d:ℝ)⁻¹) := by
  have h := (tendsto_nat_floor_mul_div_atTop
    (by positivity : 0 ≤ (d:ℝ)⁻¹)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' (Eventually.of_forall ?_)
  intro n
  simp [Function.comp_def,mul_comm (d:ℝ)⁻¹,← div_eq_mul_inv,Nat.floor_div_natCast]

theorem Pair.binary_ratio {A : Pattern} {p q d : ℕ} (h : Pair A p q)
    (C : Code A.X d) (E : Code A.Y d) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (D (A.codedTask C E n) : ℝ) / (n:ℝ)^((p:ℝ)/q))
      atTop (𝓝 ((d:ℝ)^(-((p:ℝ)/q)))) := by
  have h₁ := h.ratio.comp (Nat.tendsto_div_const_atTop hd.ne')
  have h₂ := (div_ratio d).rpow_const (p := (p:ℝ)/q) (Or.inr (by positivity))
  have h₃ := h₁.mul h₂
  rw [one_mul,Real.inv_rpow (Nat.cast_nonneg d),
    ← Real.rpow_neg (Nat.cast_nonneg d)] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  simp only [Function.comp_apply,A.binary_D C E hd hn,
    Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hp := Nat.div_pos hn hd
  have h₀ : ((n/d : ℕ) : ℝ)^((p:ℝ)/q) ≠ 0 := by positivity
  rw [div_mul_div_cancel₀ h₀]

end FirstBatch.II
