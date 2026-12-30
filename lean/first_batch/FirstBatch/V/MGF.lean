import FirstBatch.V.Partition
import FirstBatch.V.Patience
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
variable (μ : Measure α) [IsProbabilityMeasure μ] {X : α → ℝ} {h m a : ℝ}

theorem markov_on {f : α → ℝ} {A : Set α} {t : ℝ} (ht : 0 ≤ t)
    (nn : ∀ x, 0 ≤ f x) (fi : Integrable f μ) (ge : ∀ x ∈ A, t ≤ f x) :
    t * μ.real A ≤ ∫ x, f x ∂μ := by
  have sub : A ⊆ {x | t ≤ f x} := fun x hx => ge x hx
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) ht).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall nn) fi t)

theorem exp_sum (mx : Measurable X) (t : ℝ) (n : ℕ) :
    ∫ w, exp (t * spent X n w) ∂iid μ = (∫ x, exp (t * X x) ∂μ) ^ n := by
  let Z (i : ℕ) (w : ℕ → α) := X (w i)
  have mi (i : ℕ) : Measurable (Z i) := mx.comp (measurable_pi_apply _)
  have ind : iIndepFun Z (iid μ) :=
    (indep μ).comp (fun _ => X) (fun _ => mx)
  have h := ind.mgf_sum (t:=t) mi (range n)
  have e (i : ℕ) : mgf (Z i) (iid μ) t = ∫ x, exp (t*X x) ∂μ :=
    coord_mean μ (measurable_const.mul mx).exp i
  simp only [e,prod_const,card_range] at h
  rw [show (∑ i ∈ range n, Z i) = spent X n by funext w; simp [Z,spent]] at h
  exact h

def slope := 1 - exp (-1)
theorem slope_half : 1/2 ≤ slope := by
  have e := Real.add_one_le_exp 1
  rw [slope,exp_neg]
  have : (exp 1)⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr (by linarith)
  linarith

theorem exp_secant {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    exp (-x) ≤ 1 - slope*x := by
  have q := convexOn_exp.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ 0)
    hx (sub_nonneg.mpr h) (show x+(1-x)=1 by ring)
  simp only [smul_eq_mul,mul_neg_one,mul_zero,add_zero,exp_zero,mul_one] at q
  unfold slope
  linarith

theorem Cost.int (c : Cost X h) : Integrable X μ :=
  bounded_int c.meas fun x => ⟨c.nonneg x,c.hi x⟩

theorem one_laplace (c : Cost X m) (hm : 0 < m) (ha : a ≤ ∫ x, X x ∂μ) :
    ∫ x, exp (-(1/m)*X x) ∂μ ≤ exp (-slope*a/m) := by
  have e (x) : -(1/m)*X x = -(X x / m) := by ring
  have i : Integrable (fun x => exp (-(1/m)*X x)) μ := by
    apply bounded_int (C:=1) (measurable_const.mul c.meas).exp
    intro x
    rw [e]
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (c.nonneg x) hm.le))⟩
  have j := ((c.int μ).div_const m).const_mul slope
  have p : (∫ x, exp (-(1/m)*X x) ∂μ) ≤ ∫ x, 1 - slope*(X x/m) ∂μ := by
    refine integral_mono i ((integrable_const _).sub j) (fun x => ?_)
    rw [e]
    exact exp_secant (div_nonneg (c.nonneg x) hm.le) ((div_le_one hm).mpr (c.hi _))
  erw [integral_sub (integrable_const _) j,integral_const_mul,integral_div] at p
  simp at p
  apply le_trans _ (Real.add_one_le_exp _)
  have q := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hm.le)
    (show 0 ≤ slope by linarith [slope_half])
  rw [neg_mul,neg_div,mul_div_assoc]
  simp only [one_div,neg_mul]
  linarith

theorem laplace (c : Cost X m) (hm : 0 < m) (ha : a ≤ ∫ x, X x ∂μ) (k : ℕ) :
    ∫ w, exp (-(1/m)*spent X k w) ∂iid μ ≤ exp (k * (-slope*a/m)) := by
  rw [exp_sum μ c.meas,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => (exp_pos _).le))
    (one_laplace μ c hm ha) _

end
end FirstBatch.V
