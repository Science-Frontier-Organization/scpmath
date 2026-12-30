import FirstBatch.V.MGF
import Mathlib.Data.Complex.ExponentialBounds

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
variable (μ : Measure α) [IsProbabilityMeasure μ] {X : α → ℝ} {m a C : ℝ}

/-- Markov controls too few completed rounds, including the case n=0. -/
theorem too_few (c : Cost X m) (hm : 0 < m) (ha : 0 < a)
    (hx : ∫ x, X x ∂μ ≤ 2*a) (hc : 0 < C) :
    (iid μ).real {w | done X m w < ⌊m/(C*a)⌋₊} ≤ 2/C := by
  let n := ⌊m/(C*a)⌋₊
  have e (w : ℕ → α) (g : done X m w < n) : m ≤ spent X n w :=
    le_of_lt (lt_of_not_ge (fun h => (not_le.mpr g) ((c.done_ge w hm.le n).mpr h)))
  have b := markov_on (iid μ) (A:={w | done X m w < n}) hm.le
    (fun w => (Nat.cast_nonneg _).trans (c.bounds w n).1) (spent_int μ (c.int μ) n) e
  rw [spent_mean μ (c.int μ) c.meas] at b
  apply le_of_mul_le_mul_left _ hm
  refine b.trans ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)).trans ?_)
  have p : (n:ℝ) ≤ m/(C*a) := Nat.floor_le (by positivity)
  exact (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ 2*a)).trans_eq (by field_simp; ring)

theorem too_many (c : Cost X m) (hm : 0 < m) (ha : 0 < a)
    (hx : a ≤ ∫ x, X x ∂μ) (C : ℝ) :
    (iid μ).real {w | ⌈C*m/a⌉₊ ≤ done X m w} ≤ exp (1-C*slope) := by
  let k := ⌈C*m/a⌉₊
  let f := fun w => exp (-(1/m) * spent X k w)
  have fi : Integrable f (iid μ) := by
    refine bounded_int (C:=1) (measurable_const.mul (meas_spent c.meas k)).exp (fun w => ?_)
    have g := (Nat.cast_nonneg _).trans (c.bounds w k).1
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) g)⟩
  have ge (w : ℕ → α) (hw : k ≤ done X m w) : exp (-1) ≤ f w := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_mul,neg_le_neg_iff,one_div,inv_mul_le_iff₀ hm,mul_one]
    exact (c.done_ge w hm.le k).mp hw
  have b := markov_on (iid μ) (A:={w | k ≤ done X m w}) (exp_pos (-1)).le
    (fun w => (exp_pos _).le) fi ge
  apply le_of_mul_le_mul_left _ (exp_pos (-1))
  refine (b.trans (laplace μ c hm hx _)).trans ?_
  rw [←exp_add,exp_le_exp]
  have q := (div_le_iff₀ ha).mp (show C*m/a ≤ (k:ℝ) from Nat.le_ceil _)
  have v := mul_le_mul_of_nonneg_left q (show 0 ≤ slope by linarith [slope_half])
  rw [←mul_div_assoc,div_le_iff₀ hm]
  linarith

theorem lemma61 (c : Cost X m) (hm : 0 < m) (ha : 0 < a)
    (hx : a ≤ ∫ x, X x ∂μ) (hy : ∫ x, X x ∂μ ≤ 2*a) (hc : 0 < C) :
    (iid μ).real {w | done X m w < ⌊m/(C*a)⌋₊} ≤ 2/C ∧
    (iid μ).real {w | ⌈C*m/a⌉₊ ≤ done X m w} ≤ exp (1-C*(1-exp (-1))) :=
  ⟨too_few μ c hm ha hy hc,too_many μ c hm ha hx C⟩

theorem tiny_tail : exp (1 - 64*slope) < 1/160 := by
  have h : 1-64*slope ≤ -(6:ℝ) := by linarith [slope_half]
  refine (exp_le_exp.mpr h).trans_lt ?_
  rw [exp_neg,one_div,inv_lt_inv₀ (exp_pos _) (by norm_num)]
  have e : (5:ℝ)/2 ≤ exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have b := pow_le_pow_left₀ (by norm_num) e 6
  rw [← exp_nat_mul] at b
  norm_num at b
  linarith
#print axioms lemma61

end
end FirstBatch.V
