import FirstBatch.V.MGF
import FirstBatch.V.Median
import Mathlib.Data.Complex.ExponentialBounds

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped Classical

def bad (A : Set α) (x : α) : ℝ := if x ∈ A then 0 else 1

theorem meas_bad {A : Set α} (h : MeasurableSet A) : Measurable (bad A) :=
  Measurable.ite h measurable_const measurable_const

omit [MeasurableSpace α] in
theorem bad_range (A : Set α) (x : α) : 0 ≤ bad A x ∧ bad A x ≤ 1 := by
  unfold bad
  split_ifs <;> norm_num

omit [MeasurableSpace α] in
theorem bad_sum (A : Set α) (w : ℕ → α) (n : ℕ) :
    spent (bad A) n w + ((range n).filter (fun i => w i ∈ A)).card = (n:ℝ) := by
  have e : (∑ i ∈ range n, if w i ∈ A then (1:ℝ) else 0) =
      ((range n).filter (fun i => w i ∈ A)).card := by
    rw [← sum_filter]
    simp
  rw [← e,spent,←sum_add_distrib]
  have z (i : ℕ) : bad A (w i) + (if w i ∈ A then (1:ℝ) else 0) = 1 := by
    unfold bad; split_ifs <;> norm_num
  simp only [z,sum_const,card_range,nsmul_eq_mul,mul_one]

variable (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}

theorem bern_exp (h : MeasurableSet A) (p : μ.real Aᶜ ≤ 1/10) :
    (∫ x, exp (2 * log 3 * bad A x) ∂μ) ≤ 9/5 := by
  have e : (fun x => exp (2 * log 3 * bad A x)) =
      fun x => (1:ℝ) + Aᶜ.indicator (fun _ => (8:ℝ)) x := by
    funext x
    by_cases g : x ∈ A
    · simp [bad,g]
    · have k : exp (2 * log 3) = 9 := by
        rw [two_mul,exp_add,exp_log (by norm_num)]
        norm_num
      simp [bad,g,k]
      norm_num
  rw [e,integral_add (integrable_const _) ((integrable_const _).indicator h.compl),
    integral_indicator_const _ h.compl]
  simp
  linarith

/-- Direct Chernoff argument for (6.26). -/
theorem bad_tail (h : MeasurableSet A) (p : μ.real Aᶜ ≤ 1/10) (n : ℕ) :
    (iid μ).real {w | (n:ℝ) ≤ 2 * spent (bad A) n w} ≤ (3/5:ℝ)^n := by
  let f := fun w => exp (2 * log 3 * spent (bad A) n w)
  have lt : 0 < log 3 := Real.log_pos (by norm_num)
  have m := meas_spent (meas_bad h) n
  have i : Integrable f (iid μ) := by
    refine bounded_int (C:=exp (2*log 3*n)) (measurable_const.mul m).exp (fun w => ?_)
    refine ⟨(exp_pos _).le,exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    linarith [bad_sum A w n,
      Nat.cast_nonneg (α:=ℝ) ((range n).filter (fun i => w i ∈ A)).card]
  have g (w : ℕ → α) (t : (n:ℝ) ≤ 2*spent (bad A) n w) : (3:ℝ)^n ≤ f w := by
    have e : (3:ℝ)^n = exp (n*log 3) := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [e]
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right t lt.le])
  have q := markov_on (iid μ) (A:={w | (n:ℝ) ≤ 2*spent (bad A) n w}) (t:=(3:ℝ)^n)
    (by positivity) (fun _ => (exp_pos _).le) i g
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<3^n by positivity)
  refine q.trans ?_
  rw [exp_sum μ (meas_bad h),← mul_pow,show (3:ℝ)*(3/5)=9/5 by norm_num]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => (exp_pos _).le)) (bern_exp μ h p) _

theorem chernoff_constant : (51:ℝ)/100 < log (25/9)/2 := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2), Real.lt_log_iff_exp_lt (by norm_num)]
  have e : exp (1/50) ≤ 50/49 := by
    have a := add_one_le_exp (-(1/50))
    rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)] at a
    linarith
  rw [show (51:ℝ)/100 * 2 = 1 + 1/50 by norm_num,exp_add]
  refine (mul_le_mul Real.exp_one_lt_d9.le e (exp_pos _).le (by norm_num)).trans_lt ?_
  norm_num

theorem chernoff (n : ℕ) :
    (3/5:ℝ)^n = exp (-(n:ℝ) * (log (25/9)/2)) := by
  rw [neg_mul,←mul_neg,exp_nat_mul]
  have e : exp (-(log (25/9)/2)) = 3/5 := by
    rw [exp_neg,inv_eq_iff_eq_inv]
    have p := Real.exp_pos (log (25/9)/2)
    have h : exp (log (25/9)/2) * exp (log (25/9)/2) = 25/9 := by
      rw [←exp_add, add_halves,exp_log (by norm_num)]
    norm_num
    nlinarith
  rw [e]

theorem amplify {δ : ℝ} (hd : 0 < δ) {k : ℕ} (hk : 8 * log (1/δ) ≤ (↑(2*k+1:ℕ):ℝ))
    (h : MeasurableSet A) (p : μ.real Aᶜ ≤ 1/10) {E : Set (ℕ → α)}
    (ok : ∀ w, ∀ G : Finset ℕ, G ⊆ range (2*k+1) → k < G.card →
      (∀ i ∈ G, w i ∈ A) → w ∈ E) :
    1-δ ≤ (iid μ).real E := by
  let n := 2*k+1
  let S := {w | (n:ℝ) ≤ 2*spent (bad A) n w}
  have ms : MeasurableSet S := measurableSet_le measurable_const
    ((meas_spent (meas_bad h) n).const_mul _)
  have sub : Sᶜ ⊆ E := by
    intro w hw
    let G := (range n).filter fun i => w i ∈ A
    refine ok w G (filter_subset _ _) ?_ (fun i hi => (mem_filter.mp hi).2)
    have u : 2 * spent (bad A) n w < n := lt_of_not_ge hw
    have t : spent (bad A) n w + G.card = (n:ℝ) := bad_sum A w n
    have b : (n:ℝ) < 2 * G.card := by linarith
    have : n < 2 * G.card := by exact_mod_cast b
    omega
  have pr : (iid μ).real S ≤ δ := by
    refine (bad_tail μ h p n).trans ?_
    rw [chernoff,←Real.exp_log hd,Real.exp_le_exp]
    rw [one_div,Real.log_inv] at hk
    have e : 8*(-log δ) ≤ (n:ℝ) := hk
    linarith [mul_le_mul_of_nonneg_left chernoff_constant.le (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) n]
  apply le_trans _ (measureReal_mono sub)
  rw [measureReal_compl ms]
  simpa using (sub_le_sub_left pr (1:ℝ))

#print axioms amplify

end
end FirstBatch.V
