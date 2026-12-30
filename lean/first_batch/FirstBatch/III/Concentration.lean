import FirstBatch.III.Reduction
import FirstBatch.III.Binomial

/-! # A two-sided exponential bound for the empirical Bernoulli mean -/

noncomputable section
open Finset Real
namespace FirstBatch.III

variable {m : ℕ} {L ε δ h : ℝ}

private def value (b : Bit) : ℝ := if b = 1 then 1 else 0

private theorem one_mgf (t : Prob) {a : ℝ} (ha : |a| ≤ 1) :
    (bern t).mean (fun b => exp (a * (value b - t.val))) ≤ exp (a^2) := by
  have ht := t.2.2
  have ht' := t.2.1
  have he (b : Bit) :
      exp (a * (value b - t.val)) ≤ 1 + a * (value b - t.val) + a^2 := by
    have h : |value b - t.val| ≤ 1 := by
      unfold value
      split <;> rw [abs_le] <;> constructor <;> linarith
    have hu : |a * (value b - t.val)| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h
    have hq : (a * (value b - t.val))^2 ≤ a^2 := sq_le_sq.mpr hu
    have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (hu.trans ha))).2
    linarith
  have he₀ := mul_le_mul_of_nonneg_left (he 0) (sub_nonneg.mpr ht)
  have he₁ := mul_le_mul_of_nonneg_left (he 1) ht'
  rw [mean_bern]
  refine (add_le_add he₀ he₁).trans ?_
  simp only [value, zero_ne_one, ↓reduceIte]
  linarith [add_one_le_exp (a^2)]

theorem centered_mgf (t : Prob) (m : ℕ) {a : ℝ} (ha : |a| ≤ 1) :
    ((bern t).iid m).mean (fun w => exp (a * ((ones w : ℝ) - m*t.val))) ≤
      exp (m*a^2) := by
  have hh (w : Word m) :
      exp (a * ((ones w : ℝ) - m*t.val)) = ∏ i, exp (a * (value (w i) - t.val)) := by
    rw [← exp_sum, ← mul_sum, sum_sub_distrib]
    simp [ones, value, ← sum_filter]
  simp only [hh]
  rw [Law.iid_product (bern t) m (fun b => exp (a * (value b - t.val))), exp_nat_mul]
  exact pow_le_pow_left₀ ((bern t).mean_nonneg fun _ => (exp_pos _).le) (one_mgf t ha) _

def empiricalRule (m : ℕ) : BernRule m := fun w => Random.point ((ones w : ℝ) / m)

private theorem exponential_test (t : Prob) (hm : 0 < m) (hL : 0 < L)
    (hh : 0 < h) (w : Word m) :
    exp (m*h^2/2) * score (Loss.failure (L*h)) L 1 t.val ((ones w : ℝ) / m) ≤
      exp (h/2 * ((ones w:ℝ)-m*t.val)) + exp (-(h/2) * ((ones w:ℝ)-m*t.val)) := by
  refine (mul_le_mul_of_nonneg_left (score_better _ hL.le t.2 _) (exp_pos _).le).trans ?_
  rw [Loss.failure_apply]
  split
  next he =>
    rw [mul_one]
    have hx := (lt_abs.mp ((mul_lt_mul_left hL).mp he))
    have hm' : 0 < (m:ℝ) := by positivity
    rcases hx with hp | hn
    · have hp' := (lt_div_iff₀ hm').mp ((lt_sub_iff_add_lt).mp hp)
      refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hp'.le hh.le]
    · have hn' : (ones w : ℝ) / m < t.val - h := by linarith
      have hv := (div_lt_iff₀ hm').mp hn'
      refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
      nlinarith [mul_le_mul_of_nonneg_left hv.le hh.le]
  next =>
    rw [mul_zero]
    exact add_nonneg (exp_pos _).le (exp_pos _).le

theorem empirical_tail (hm : 0 < m) (hL : 0 < L) (hh : 0 < h) (hu : h ≤ 1/8)
    (t : Prob) :
    bernRisk (Loss.failure (L*h)) L (empiricalRule m) t ≤ 2 * exp (-(m:ℝ)*h^2/4) := by
  let p := (bern t).iid m
  have hb := p.mean_mono (exponential_test t hm hL hh)
  rw [Law.mean_mul, Law.mean_add] at hb
  have ha : |h/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hpos := centered_mgf t m ha
  have hneg := centered_mgf t m (show |-(h/2)| ≤ 1 by rw [abs_neg]; exact ha)
  have he := hb.trans (add_le_add hpos hneg)
  unfold bernRisk empiricalRule
  simp only [Random.avg_point]
  apply le_of_mul_le_mul_left _ (exp_pos (m*h^2/2))
  refine he.trans_eq ?_
  rw [neg_sq, mul_left_comm _ (2:ℝ), ← exp_add, ← two_mul]
  congr 2
  ring

theorem empirical_sufficient (hL : 0 < L) (hh : 0 < h) (hu : h ≤ 1/8)
    (hδ : 0 < δ) (hd : δ ≤ 1/8) (hm : 8 * log (1/δ) ≤ m*h^2) :
    δ ∈ guarantees (bernRisk (m := m) (Loss.failure (L*h)) L) := by
  have hp : 0 < log (1/δ) := log_pos ((one_lt_div hδ).mpr (by linarith))
  have hm' : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero, zero_mul] at hm
    linarith
  refine ⟨empiricalRule m, fun t => (empirical_tail hm' hL hh hu t).trans ?_⟩
  have he : exp (-(m:ℝ)*h^2/4) ≤ exp (log δ + log δ) := by
    rw [one_div, log_inv] at hm
    exact exp_le_exp.mpr (by linarith)
  rw [exp_add, exp_log hδ] at he
  nlinarith

end FirstBatch.III
