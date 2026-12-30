import FirstBatch.IV.HistoryPoly

namespace FirstBatch.IV.Checks
open Finset

/-! A finite, two-sided version of (6.27) without invoking an
external asymptotic expansion. Use the full exponential series above,
and a single term at floor(sqrt(bn) - b) below. -/

open Real Filter
open scoped Topology
noncomputable section

lemma coeff_pos (b j : ℕ) : 0 ≤ coeff b j := by unfold coeff; positivity

lemma mean_ge (b n j : ℕ) (h : j ≤ n) :
    n.choose j * coeff b j ≤ meanX b n := by
  rw [exact_mean,poly]
  exact single_le_sum (f:=fun i => (n.choose i:ℝ) * coeff b i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (coeff_pos ..)) (mem_range.mpr (Nat.lt_succ_of_le h))

lemma mean_one (b n : ℕ) : 1 ≤ meanX b n := by simpa [coeff] using mean_ge b n 0 (Nat.zero_le _)

lemma term_eq (b n j : ℕ) : (n.choose j:ℝ) * coeff b j =
    n.descFactorial j * (b:ℝ)^j / (j.factorial:ℝ)^2 := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,coeff]
  field_simp
  ring

theorem upper (b n : ℕ) :
    log (meanX b n) ≤ 2 * √((b:ℝ)*n) := by
  let t := √((b:ℝ)*n)
  have nt : 0 ≤ t := sqrt_nonneg _
  have tsq : t ^ 2 = (b:ℝ)*n := Real.sq_sqrt (by positivity)
  have h (j : ℕ) : (n.choose j:ℝ) * coeff b j ≤ (t^j / j.factorial)^2 := by
    rw [term_eq,div_pow,←pow_mul,Nat.mul_comm,pow_mul,tsq,mul_pow,mul_comm _ ((n:ℝ)^j)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.descFactorial_le_pow n j) (by positivity)) (by positivity)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (mean_one b n))]
  rw [exact_mean,poly,two_mul,Real.exp_add,←sq]
  exact (sum_le_sum (fun j _ => h j)).trans
    ((sum_sq_le_sq_sum_of_nonneg (f:=fun j => t^j / j.factorial)
      (fun _ _ => by positivity)).trans
      (pow_le_pow_left₀ (by positivity) (Real.sum_le_exp_of_nonneg nt _) _))

lemma log_factorial (j : ℕ) (hj : 0 < j) :
    log j.factorial ≤ (j+1:ℝ) * log j - j + 1 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hp : (0:ℝ) < j := by exact_mod_cast hj
    have e := Real.log_le_sub_one_of_pos (show 0 < (j:ℝ)/(j+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at e
    have v := mul_le_mul_of_nonneg_left e (show 0 ≤ (j:ℝ)+1 by positivity)
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at v
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity)
      (by positivity)]
    linarith

lemma single_term (b n j : ℕ) (hj : 0 < j) (hn : j ≤ n)
    (h : (j:ℝ)^2 ≤ (b:ℝ) * ((n:ℝ) - j)) :
    2 * ((j:ℝ) - 1 - log j) ≤ log (meanX b n) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have s : (j:ℝ)^2 ≤ ((n+1-j:ℕ):ℝ) * (b:ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    nlinarith
  have low : ((j:ℝ)^j / j.factorial)^2 ≤ meanX b n := by
    apply le_trans _ (mean_ge _ _ _ hn)
    rw [term_eq,div_pow,←pow_mul,Nat.mul_comm,pow_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans (pow_le_pow_left₀ (sq_nonneg _) s j)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.pow_sub_le_descFactorial n j) (by positivity)
  refine le_trans ?_ (Real.log_le_log (by positivity) low)
  rw [Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_pow]
  push_cast
  linarith [log_factorial j hj]

theorem lower (b n : ℕ) (hb : 0 < b) :
    2 * √((b:ℝ)*n) - 2 * ((b:ℝ) + 2 + log (n+2)) ≤ log (meanX b n) := by
  let t := √((b:ℝ)*n)
  have eb : (0:ℝ) < b := by exact_mod_cast hb
  have en : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have ts : t^2 = (b:ℝ)*n := Real.sq_sqrt (by positivity)
  have lp : 0 ≤ log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
  change 2*t - _ ≤ _
  by_cases small : t < (b:ℝ)+1
  · linarith [Real.log_nonneg (mean_one b n)]
  have he : 1 ≤ t-b := by linarith
  let j := ⌊t-b⌋₊
  have hj : 1 ≤ j := (Nat.le_floor (by push_cast; exact he : ((1:ℕ):ℝ) ≤ t-b))
  have p : (0:ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have ub : (j:ℝ) ≤ t-b := Nat.floor_le (by linarith)
  have lb : t-b < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have s : (j:ℝ)^2 ≤ (b:ℝ) * ((n:ℝ) - j) := by
    nlinarith [sq_nonneg ((j:ℝ)+b),mul_nonneg eb.le p.le,
      pow_le_pow_left₀ (show (0:ℝ) ≤ j+b by positivity)
        (show (j:ℝ)+b ≤ t by linarith) 2]
  have v : (j:ℝ) ≤ n := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg eb (sub_neg.mpr h)]
  have k := single_term b n j hj (by exact_mod_cast v) s
  have lg := Real.log_le_log p (show (j:ℝ) ≤ n+2 by linarith)
  linarith

/-- Equation (6.27). The absolute error is explicit even before taking a limit. -/
theorem eq627 (b : ℕ) (hb : 0 < b) :
    (fun n : ℕ => log (meanX b n) - 2 * √((b:ℝ)*n)) =O[atTop]
      (fun n => log ((n:ℝ)+2)) := by
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine Asymptotics.IsBigO.of_bound (2 * (((b:ℝ)+2)/log 2 + 1)) ?_
  refine Eventually.of_forall fun n => ?_
  have a : log 2 ≤ log ((n:ℝ)+2) := Real.log_le_log (by norm_num)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have z := mul_le_mul_of_nonneg_left a
    (show 0 ≤ ((b:ℝ)+2)/log 2 by positivity)
  rw [div_mul_cancel₀ _ l.ne'] at z
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (l.trans_le a),
    abs_of_nonpos (sub_nonpos.mpr (upper b n))]
  linarith [lower b n hb]

#print axioms eq627
end
end FirstBatch.IV.Checks
