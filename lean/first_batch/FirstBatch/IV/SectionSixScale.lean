import FirstBatch.IV.CoupledMean

/-! # Scaling the Poisson variance and comparing polylogarithms in §6.4 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → Cloud} {b n : ℕ} {μ v : ℝ} {T : ℕ → Measure (Sample b × Ω)}

namespace Comparison

def factor (b : ℕ) := Real.sqrt (speed b + tolerance b)
lemma factor_nonneg (b : ℕ) : 0 ≤ factor b := Real.sqrt_nonneg _

lemma root_clock (b : ℕ) (hn : 0 < n) :
    Real.sqrt (clock b (n+1)+1) ≤ factor b * fourthRoot n :=
  (Real.sqrt_le_sqrt (horizon_ge b n)).trans (scale_level_le hn le_rfl)

lemma log_scale (hn : 2 ≤ n) :
    ell n ≤ (2 + (Real.log 2)⁻¹) * Real.log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have he : (n:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith
  have h₂ := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Nat.cast_ofNat] at h₂
  rw [ell,add_mul,inv_mul_eq_div]
  linarith [(one_le_div h₀).mpr h₁]

lemma centered_scale (p : Process P A volume) (hb : 0 < b) (hn : 0 < n) :
    Real.sqrt (V P A (clock b (n+1))) ≤ (66 * factor b) * fourthRoot n := by
  have h := Real.sqrt_le_sqrt (p.global_var (clock_pos hb (Nat.succ_pos n)).le)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4356),add_comm (1:ℝ),
    show Real.sqrt 4356 = 66 by
      rw [show (4356:ℝ) = 66^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 66)]] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (root_clock b hn) (by norm_num))

lemma clock_center (b n : ℕ) (v : ℝ) :
    v * clock b (n+1) = 2*v * Real.sqrt ((b:ℝ) * (n+1)) := by
  rw [clock,Real.sqrt_mul (by positivity : (0:ℝ) ≤ b),Nat.cast_succ]
  ring

end Comparison
open Comparison

/-- (6.23) at every positive n, with the intermediate square-root error. -/
theorem Poisson.Process.equation623_bound (p : Process P A volume) (r : Rates P A μ v)
    (hb : 0 < b) (hn : 0 < n) :
    |V P A (clock b (n+1)) - 2*v * Real.sqrt ((b:ℝ)*(n+1))| ≤
      21000 * Real.sqrt (clock b (n+1)) ∧
    21000 * Real.sqrt (clock b (n+1)) ≤ (21000 * factor b) * fourthRoot n := by
  rw [←clock_center, mul_assoc]
  exact ⟨p.variance_sharp r (clock_one hb n),mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)).trans (root_clock b hn))
    (by norm_num)⟩

theorem Poisson.Process.equation623 (p : Process P A volume) (r : Rates P A μ v)
    (hb : 0 < b) :
    (fun n : ℕ => V P A (clock b (n+1)) - 2*v * Real.sqrt ((b:ℝ)*(n+1))) =O[atTop]
      (fun n => fourthRoot n) := by
  apply Asymptotics.IsBigO.of_bound (21000 * factor b)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e := p.equation623_bound r hb hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (fourthRoot_pos (by positivity))]
  exact e.1.trans e.2

end
end FirstBatch.IV
