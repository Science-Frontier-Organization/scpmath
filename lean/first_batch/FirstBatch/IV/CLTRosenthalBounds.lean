import FirstBatch.IV.PowerBounds
import Mathlib.Probability.Integration

/-! # IV Appendix A.2. A signed Taylor bound valid for odd and even powers -/

namespace FirstBatch.IV.Rosenthal
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

def localConst : ℕ → ℝ
  | 0 => 1
  | m+1 => (m:ℝ)+2 + 2 * localConst m

def stepConst (m : ℕ) := localConst m + (2:ℝ)^(m+2) + (m+2)

def slope (m : ℕ) (x : ℝ) := ((m:ℝ)+2) * |x|^m * x

lemma local_nonneg (m : ℕ) : 0 ≤ localConst m := by
  induction m with
  | zero => simp [localConst]
  | succ m ih => rw [localConst]; positivity

lemma step_nonneg (m : ℕ) : 0 ≤ stepConst m := by
  have := local_nonneg m
  unfold stepConst
  positivity

lemma taylor (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ u+v) (hh : u+v ≤ 2*u) :
    (u+v)^(m+2) ≤ u^(m+2) + ((m:ℝ)+2)*u^(m+1)*v + localConst m*u^m*v^2 := by
  induction m with
  | zero => simp only [localConst,Nat.cast_zero]; exact le_of_eq (by ring)
  | succ m ih =>
    have hn := local_nonneg m
    have hs := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ localConst m*u^m*v^2 by positivity)
    calc
      _ = (u+v)^(m+2)*(u+v) := by ring
      _ ≤ (u^(m+2) + ((m:ℝ)+2)*u^(m+1)*v + localConst m*u^m*v^2)*(u+v) :=
        mul_le_mul_of_nonneg_right ih hz
      _ ≤ _ := by
        rw [localConst,Nat.cast_succ]
        simp only [pow_add]
        linarith only [hs]

lemma small (m : ℕ) {x y : ℝ} (h : |y| ≤ |x|) :
    |x+y|^(m+2) ≤ |x|^(m+2) + slope m x*y + localConst m*|x|^m*y^2 := by
  have hx := abs_nonneg x
  obtain ⟨hn,hp⟩ := abs_le.mp h
  rcases le_total 0 x with hu|hu
  · rw [abs_of_nonneg hu] at hn hp
    have hl : 0 ≤ x+y := by linarith
    unfold slope
    rw [abs_of_nonneg hu,abs_of_nonneg hl]
    exact (taylor m hu hl (by linarith)).trans_eq (by ring)
  · rw [abs_of_nonpos hu] at hn hp
    have hl : x+y ≤ 0 := by linarith
    unfold slope
    rw [abs_of_nonpos hu,abs_of_nonpos hl,neg_add]
    exact (taylor m (neg_nonneg.mpr hu) (v:=-y) (by linarith) (by linarith)).trans_eq
      (by ring)

lemma slope_abs (m : ℕ) (x : ℝ) : |slope m x| = ((m:ℝ)+2)*|x|^(m+1) := by
  unfold slope
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((m:ℝ)+2)*|x|^m),pow_succ,mul_assoc]

lemma step (m : ℕ) (x y : ℝ) :
    |x+y|^(m+2) ≤ |x|^(m+2) + slope m x*y +
      stepConst m * (|x|^m*y^2 + |y|^(m+2)) := by
  have hn := local_nonneg m
  have hk := step_nonneg m
  rcases le_total |y| |x| with h|h
  · refine (small m h).trans (add_le_add le_rfl ?_)
    rw [mul_add,mul_assoc (localConst m)]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (by unfold stepConst; have := pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (m+2); linarith)
        (by positivity)) (by positivity)
  · have hy : |x+y| ≤ 2*|y| := by linarith [abs_add_le x y]
    have hb := pow_le_pow_left₀ (abs_nonneg _) hy (m+2)
    rw [mul_pow] at hb
    have he : |slope m x*y| ≤ ((m:ℝ)+2)*|y|^(m+2) := by
      rw [abs_mul,slope_abs,pow_succ |y| (m+1),← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) h _) (by positivity))
        (abs_nonneg y)
    have h₁ : 0 ≤ stepConst m * (|x|^m*y^2) := by positivity
    have h₂ : 0 ≤ localConst m * |y|^(m+2) := by positivity
    rw [mul_add]
    unfold stepConst at h₁ ⊢
    linarith only [hb,(abs_le.mp he).1,h₁,h₂,pow_nonneg (abs_nonneg x) (m+2)]

lemma absorb (m : ℕ) {V : ℝ} (hv : 0 ≤ V) (x : ℝ) :
    V * |x|^m ≤ |x|^(m+2) + V^(((m+2:ℕ):ℝ)/2) := by
  rcases le_total V (|x|^2) with h | h
  · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg hv _)
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : |x| ≤ Real.sqrt V := (Real.le_sqrt (abs_nonneg _) hv).mpr h
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he m) hv).trans_eq ?_
    calc
      _ = Real.sqrt V ^ (m+2) := by rw [pow_add,Real.sq_sqrt hv,mul_comm]
      _ = _ := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hv]
        congr 1
        ring

end
end FirstBatch.IV.Rosenthal
