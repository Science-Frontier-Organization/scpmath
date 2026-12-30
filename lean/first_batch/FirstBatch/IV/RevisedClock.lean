import FirstBatch.IV.Travel

namespace FirstBatch.IV.Revised
open Finset Filter Topology
open scoped Classical
noncomputable section


/-! §5.1, revised text. Work first with a free positive coefficient c.
All limits hold along arbitrary sequences i → ∞ with j/i → 1. -/
open Real

def time (c : ℝ) (i : ℕ) := c * √(i:ℝ)
def delta (c : ℝ) (i : ℕ) := time c (i+1) - time c i

lemma delta_eq (c : ℝ) (i : ℕ) : delta c i = c / (√((i:ℝ)+1) + √(i:ℝ)) := by
  rw [delta,time,time,Nat.cast_succ,eq_div_iff (by positivity)]
  linear_combination c * Real.sq_sqrt (by positivity : (0:ℝ) ≤ (i:ℝ)+1) -
    c * Real.sq_sqrt (Nat.cast_nonneg i)

variable {i j : ℕ → ℕ}

theorem self_ratio (hi : Tendsto i atTop atTop) :
    Tendsto (fun k => (i k:ℝ) / i k) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hi.eventually (eventually_gt_atTop 0)] with k h
  rw [div_self (by positivity : (i k:ℝ) ≠ 0)]

theorem scaled_width (c : ℝ) (hi : Tendsto i atTop atTop)
    (h : Tendsto (fun k => (j k:ℝ) / i k) atTop (𝓝 1)) :
    Tendsto (fun k => √(i k:ℝ) * delta c (j k)) atTop (𝓝 (c/2)) := by
  have t : Tendsto (fun k => (i k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hi
  have add : Tendsto (fun k => ((j k:ℝ)+1)/i k) atTop (𝓝 1) := by
    simpa only [add_div,one_div,add_zero] using h.add t.inv_tendsto_atTop
  have g := add.sqrt.add h.sqrt
  rw [sqrt_one,one_add_one_eq_two] at g
  refine (tendsto_const_nhds.div g (by norm_num : (2:ℝ) ≠ 0)).congr' ?_
  filter_upwards with k
  simp only [Pi.div_apply]
  rw [delta_eq,Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),
    ←add_div,div_div_eq_mul_div,mul_comm c, mul_div_assoc]

theorem adjacent (c : ℝ) (hi : Tendsto i atTop atTop)
    (h : Tendsto (fun k => (j k:ℝ) / i k) atTop (𝓝 1)) :
    Tendsto (fun k => (i k:ℝ) * (delta c (j k) * delta c (i k))) atTop (𝓝 (c^2/4)) := by
  have e := (scaled_width c hi h).mul (scaled_width c hi (self_ratio hi))
  rw [show c/2 * (c/2) = c^2/4 by ring] at e
  apply e.congr
  intro k
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem clock_constant {b : ℕ} {c : ℝ} (hc : 0 < c) (hi : Tendsto i atTop atTop)
    (h : Tendsto (fun k => (j k:ℝ) / i k) atTop (𝓝 1)) :
    Tendsto (fun k => (i k:ℝ) * (delta c (j k) * delta c (i k))) atTop (𝓝 (b:ℝ)) ↔
      c = 2*√(b:ℝ) := by
  have a := adjacent c hi h
  constructor
  · intro f
    have u := tendsto_nhds_unique a f
    have v : c^2 = (2*√(b:ℝ))^2 := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    nlinarith [Real.sqrt_nonneg (b:ℝ)]
  · intro e
    rw [e,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      show (2:ℝ)^2 * (b:ℝ) / 4 = b by ring] at a
    rw [e]
    exact a

#print axioms adjacent
#print axioms clock_constant
end
end FirstBatch.IV.Revised
