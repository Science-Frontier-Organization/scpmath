import FirstBatch.V.Testing
import FirstBatch.V.Majority

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped Classical

/-- The middle constant in (A.3), with both logarithms inside
the factor 1−2δ. -/
theorem eqA3 {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/10) :
    divergence δ = (1-2*δ)*(confidenceLog δ + log (1-δ)) ∧
    (8/10)*confidenceLog δ - 106/1000 ≤ divergence δ ∧
    (7/10)*confidenceLog δ ≤ (8/10)*confidenceLog δ - 106/1000 := by
  have v : log ((10:ℝ)/9) ≤ 106/1000 := by
    rw [log_le_iff_le_exp (by norm_num)]
    convert (le_trans (by norm_num : (10:ℝ)/9 ≤ (106/1000/16+1)^16)
      (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) 16)) using 1
    rw [←exp_nat_mul]
    norm_num
  have b : -(106:ℝ)/1000 ≤ log (1-δ) := by
    have a := Real.log_le_log (by norm_num : (0:ℝ)<9/10) (by linarith : 9/10 ≤ 1-δ)
    rw [show (9:ℝ)/10 = (10/9)⁻¹ by norm_num,Real.log_inv] at a
    linarith
  have c := (binary_kl hd hs).1
  have t := log_min hd hs
  refine ⟨c,?_,by linarith⟩
  rw [c]
  linarith [mul_le_mul_of_nonneg_right (by linarith : (8:ℝ)/10 ≤ 1-2*δ)
    (by linarith : 0 ≤ confidenceLog δ + log (1-δ))]

def successes (A : Set α) := A.indicator (fun _ => (1:ℝ))

theorem score_meas {A : Set α} (h : MeasurableSet A) : Measurable (successes A) :=
  measurable_const.indicator h

omit [MeasurableSpace α] in
theorem score_count (A : Set α) (n : ℕ) (w : ℕ → α) :
    spent (successes A) n w = ((range n).filter (fun i => w i ∈ A)).card := by
  simp [spent,successes,Set.indicator,←sum_filter]

variable (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}

def leftTail (A : Set α) (n : ℕ) :=
  (iid μ).real {w | spent (successes A) n w ≤ (n:ℝ)/2}

def chernoffRhs (p θ : ℝ) (n : ℕ) :=
  exp (θ*(n:ℝ)/2) * (1-p+p*exp (-θ))^n

/-- Appendix A.2. The count of successes among n independent trials.
This includes p=1, at which the optimum may be a limit. -/
theorem eqA4 (h : MeasurableSet A) (n : ℕ) {θ : ℝ} (ht : 0 < θ) :
    leftTail μ A n ≤ chernoffRhs (μ.real A) θ n := by
  let f (w) := exp (-θ * spent (successes A) n w)
  have m := meas_spent (score_meas h) n
  have i : Integrable f (iid μ) := by
    refine bounded_int (C:=1) (measurable_const.mul m).exp (fun w => ?_)
    refine ⟨(exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    rw [score_count]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg _)
  have z := markov_on (iid μ) (A:={w | spent (successes A) n w ≤ (n:ℝ)/2})
    (t:=exp (-(θ*(n:ℝ)/2))) (exp_pos _).le (fun _ => (exp_pos _).le)
    i (fun w hw => exp_le_exp.mpr (by
      have q : spent (successes A) n w ≤ (n:ℝ)/2 := hw
      linarith [mul_le_mul_of_nonneg_left q ht.le]))
  have e : (∫ x, exp (-θ * successes A x) ∂μ) =
      1-μ.real A + μ.real A * exp (-θ) := by
    have u : (fun x => exp (-θ * successes A x)) =
        fun x => if x ∈ A then exp (-θ) else 1 := by
      funext x
      by_cases a : x ∈ A <;> simp [successes,a]
    rw [u,two_valued μ h]
    ring
  unfold f at z
  rw [exp_sum μ (score_meas h),e,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at z
  exact z

def halfKL (p : ℝ) := log (1/(2*p))/2 + log (1/(2*(1-p)))/2

theorem chernoff_min {p : ℝ} (hp : 1/2 < p) (hu : p < 1) (n : ℕ) :
    let t := log (p/(1-p))
    0 < t ∧ exp (-t) = (1-p)/p ∧
    chernoffRhs p t n = exp (-(n:ℝ)*halfKL p) ∧
    ∀ θ : ℝ, chernoffRhs p t n ≤ chernoffRhs p θ n := by
  let t := log (p/(1-p))
  have a : 0 < p := by linarith
  have b : 0 < 1-p := by linarith
  have l : 0 < t := log_pos ((one_lt_div b).mpr (by linarith))
  have e : exp (-t) = (1-p)/p := by rw [exp_neg,
      show exp t = p/(1-p) from exp_log (by positivity),inv_div]
  have q : 1-p+p*exp (-t) = 2*(1-p) := by
    rw [e,mul_div_cancel₀ _ a.ne']; ring
  have z (θ : ℝ) : chernoffRhs p θ n = (exp (θ/2)*(1-p) + exp (-(θ/2))*p)^n := by
    have v : exp (-(θ/2)) = exp (θ/2) * exp (-θ) := by
      rw [←exp_add]; congr 1; ring
    rw [chernoffRhs,show θ*(n:ℝ)/2=n*(θ/2) by ring,exp_nat_mul,←mul_pow,v]
    congr 1
    ring
  refine ⟨l,e,?_,fun θ => ?_⟩
  · change chernoffRhs p t n = _
    have eq : t/2 + log (2*(1-p)) = -halfKL p := by
      unfold t halfKL
      rw [log_div a.ne' b.ne',one_div,log_inv,one_div,log_inv,
          log_mul (by norm_num) a.ne',log_mul (by norm_num) b.ne']
      ring
    rw [chernoffRhs,q,neg_mul,←mul_neg,←eq,show t*n/2=n*(t/2) by ring,
        exp_nat_mul,exp_nat_mul,exp_add,exp_log (by positivity),←mul_pow]
  · change chernoffRhs p t n ≤ chernoffRhs p θ n
    have v : exp (t/2)*(1-p) = exp (-(t/2))*p := by
      apply mul_left_cancel₀ (exp_pos (t/2)).ne'
      rw [exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne',←mul_assoc,←exp_add,add_halves,
        show exp t = p/(1-p) from exp_log (by positivity),div_mul_cancel₀ _ b.ne']
    have k (x : ℝ) : (exp (x/2)*(1-p))*(exp (-(x/2))*p) = (1-p)*p := by
      rw [mul_mul_mul_comm,←exp_add,add_neg_cancel,exp_zero,one_mul]
    rw [z,z]
    apply pow_le_pow_left₀ (by positivity)
    have d := k t
    rw [v] at d ⊢
    have h := sq_nonneg (exp (θ/2)*(1-p)-exp (-(θ/2))*p)
    nlinarith [k θ,show 0 < exp (-(t/2))*p by positivity,
      show 0 < exp (θ/2)*(1-p)+exp (-(θ/2))*p by positivity]

theorem chernoff_half (h : MeasurableSet A) (n : ℕ)
    (hp : 1/2 < μ.real A) (hu : μ.real A < 1) :
    leftTail μ A n ≤ exp (-(n:ℝ)*halfKL (μ.real A)) := by
  have q := chernoff_min hp hu n
  exact (eqA4 μ h n q.1).trans_eq q.2.2.1

theorem halfKL_nine : halfKL (9/10) = log (25/9)/2 ∧ 51/100 < halfKL (9/10) := by
  have e : halfKL (9/10) = log (25/9)/2 := by
    rw [halfKL,←add_div,←log_mul (by norm_num) (by norm_num)]
    norm_num
  exact ⟨e, e.symm ▸ chernoff_constant⟩

end
end FirstBatch.V
