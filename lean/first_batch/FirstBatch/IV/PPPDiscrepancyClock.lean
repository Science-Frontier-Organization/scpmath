import FirstBatch.IV.PPPDiscrepancyArray
import FirstBatch.IV.Clock

/-! # IV §5.3: summing squared short rates on the square-root clock -/

namespace FirstBatch.IV.Poisson.Discrepancy
open MeasureTheory ProbabilityTheory PPP Finset
open scoped NNReal unitInterval Classical
noncomputable section

abbrev Index := ℕ × ℕ

def slots (b n : ℕ) : Finset Index := Icc 1 n ×ˢ Icc 1 b

def rates (b : ℕ) (R : ℝ) (i : Index) : I :=
  ⟨shortRate b i.1 R,shortRate_nonneg _ _ _,shortRate_le_one _ _ _⟩

def cutoff (n : ℕ) : ℝ := Real.log ((n:ℝ)+2)^2
def scale (n : ℕ) : ℝ := 1 + Real.log ((n:ℝ)+2)
def sample (b n : ℕ) : Measure (Sample Index) := law (rates b (cutoff n))

instance sample_prob (b n : ℕ) : IsProbabilityMeasure (sample b n) := law_prob _

/-- Formula (5.12) with the index ranges in the paper. -/
def T₁ (b n : ℕ) : Sample Index → ℝ := total (slots b n)

lemma T₁_eq (b n : ℕ) (ω : Sample Index) :
    T₁ b n ω = ∑ i ∈ Icc 1 n, ∑ r ∈ Icc 1 b,
      |(N (i,r) ω:ℝ) - if B (i,r) ω then 1 else 0| :=
  sum_product (Icc 1 n) (Icc 1 b) (fun i => Y i ω)

lemma scale_one (n : ℕ) : 1 ≤ scale n :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))

lemma scale_nonneg (n : ℕ) : 0 ≤ scale n := zero_le_one.trans (scale_one n)

variable {b n i k : ℕ} {R : ℝ}

/-- A uniform choice of the constant in (5.15), for every b ≥ 1. -/
theorem shortRate_bound (hb : 0 < b) (hi : 0 < i) (hR : 0 ≤ R) :
    shortRate b i R ≤ min 1 (2*(R+1) / Real.sqrt ((i:ℝ)+1)) := by
  refine le_min (shortRate_le_one _ _ _) ?_
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hc : (i:ℝ)+1 ≤ 4*(b*i:ℝ) := by nlinarith
  apply (pow_le_pow_iff_left₀ (shortRate_nonneg _ _ _) (by positivity) (by decide : 2 ≠ 0)).mp
  refine (shortRate_sq hb hi hR).trans ?_
  rw [div_pow,Real.sq_sqrt (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ R^2 * (4*(b*i:ℝ)) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = (2*R)^2 * (b*i:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

lemma budget_eq (b n : ℕ) (R : ℝ) :
    budget (rates b R) (slots b n) = (b:ℝ) * ∑ i ∈ Icc 1 n, shortRate b i R ^ 2 := by
  simp only [budget,slots,rates,sum_product,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    nsmul_eq_mul,mul_sum]

/-- Equation (5.16) after summing over all b slots of each row. -/
theorem budget_le (hb : 0 < b) (n : ℕ) (hR : 0 ≤ R) :
    budget (rates b R) (slots b n) ≤ R^2 * (1+Real.log (n+1)) := by
  rw [budget_eq]
  refine (mul_le_mul_of_nonneg_left (shortRate_total_le hb n hR) (Nat.cast_nonneg b)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

lemma budget_cutoff (hb : 0 < b) (n : ℕ) :
    budget (rates b (cutoff n)) (slots b n) ≤ scale n ^ 5 := by
  refine (budget_le hb n (show 0 ≤ cutoff n from sq_nonneg _)).trans ?_
  have h : 0 ≤ Real.log ((n:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [cutoff,← pow_mul,show 2*2 = 4 by rfl,pow_succ (scale n) 4]
  exact mul_le_mul (pow_le_pow_left₀ h (le_add_of_nonneg_left zero_le_one) _)
    (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
    (add_nonneg zero_le_one (Real.log_nonneg (by simp))) (by positivity)

def totalConst (k : ℕ) : ℝ := positiveConst k * (1 + gapConst k)

lemma totalConst_nonneg (k : ℕ) : 0 ≤ totalConst k :=
  mul_nonneg (positiveConst_nonneg k) (add_nonneg zero_le_one (gapConst_nonneg k))

theorem T₁_moment (hb : 0 < b) (n : ℕ) (hk : 0 < k) :
    Integrable (fun ω => T₁ b n ω ^ k) (sample b n) ∧
    (∫ ω, T₁ b n ω ^ k ∂sample b n) ≤ totalConst k * (scale n ^ 5)^k := by
  obtain ⟨hi,he⟩ := total_moment (rates b (cutoff n)) (slots b n) hk
  refine ⟨hi,he.trans ?_⟩
  rw [totalConst,mul_assoc,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (positiveConst_nonneg _)
  have h := budget_cutoff hb n
  exact add_le_add (pow_le_pow_left₀ (budget_nonneg _ _) h _)
    (mul_le_mul_of_nonneg_left (h.trans (le_self_pow₀ (one_le_pow₀ (scale_one n)) hk.ne'))
      (gapConst_nonneg k))

end
end FirstBatch.IV.Poisson.Discrepancy
