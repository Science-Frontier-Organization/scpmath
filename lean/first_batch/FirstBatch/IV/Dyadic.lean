import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative stability of approximately additive sequences

Dividing a dyadic dilation of a nearly additive function by its scale
produces an exactly additive limit.  The same argument handles a bounded
defect and a defect of order the square root of the length.
-/

open Filter Topology

namespace FirstBatch.IV
noncomputable section

variable {f g : ℕ → ℝ}

def dilate (f : ℕ → ℝ) (n k : ℕ) := f (2^k*n) / (2:ℝ)^k

lemma scale_error
    (hs : ∀ n, g (n+n) ≤ (3/2)*g n) (n k : ℕ) :
    g (2^k*n) / (2:ℝ)^k ≤ g n * (3/4)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,two_mul,pow_succ,pow_succ]
    calc
      _ ≤ (3/2*g (2^k*n)) / ((2:ℝ)^k*2) :=
        div_le_div_of_nonneg_right (hs _) (by positivity)
      _ = (g (2^k*n) / (2:ℝ)^k) * (3/4) := by field_simp; ring
      _ ≤ _ := by rw [← mul_assoc]; gcongr

lemma dilate_error (hs : ∀ n, g (n+n) ≤ (3/2)*g n)
    (he : ∀ a b, |f (a+b) - f a - f b| ≤ g (a+b)) (a b k : ℕ) :
    |dilate f (a+b) k - dilate f a k - dilate f b k| ≤ g (a+b) * (3/4)^k := by
  unfold dilate
  rw [← sub_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  refine le_trans ?_ (scale_error hs (a+b) k)
  rw [mul_add]
  exact div_le_div_of_nonneg_right (he _ _) (by positivity)

theorem dyadic_stability (hs : ∀ n, g (n+n) ≤ (3/2)*g n)
    (he : ∀ a b, |f (a+b) - f a - f b| ≤ g (a+b)) :
    ∃ c : ℝ, (∀ n, Tendsto (dilate f n) atTop (𝓝 (c*n))) ∧
      ∀ n, |f n - c*n| ≤ 3*g n := by
  have hd (n k : ℕ) : dist (dilate f n k) (dilate f n (k+1)) ≤ g (n+n)/2 * (3/4)^k := by
    have h := dilate_error hs he n n k
    have ha : dilate f n (k+1) = dilate f (n+n) k / 2 := by
      unfold dilate
      rw [pow_succ',mul_assoc,two_mul,mul_add,pow_succ]
      field_simp
    rw [Real.dist_eq,ha,abs_le]
    rw [abs_le] at h
    constructor <;> linarith [h.1,h.2]
  have hc (n) := cauchySeq_of_le_geometric (3/4) _ (by norm_num) (hd n)
  choose L hL using fun n => cauchySeq_tendsto_of_complete (hc n)
  have h_add (a b) : L (a+b) = L a + L b := by
    have h₁ := (((hL (a+b)).sub (hL a)).sub (hL b)).abs
    have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 < 1)).const_mul (g (a+b))
    have h₃ := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall (dilate_error hs he a b))
    rw [mul_zero,abs_nonpos_iff] at h₃
    linarith
  have hl (n : ℕ) : L n = L 1*n := by
    induction n with
    | zero => have h := h_add 0 0; simp at h; simp [h]
    | succ n ih => rw [h_add,ih,Nat.cast_succ]; ring
  refine ⟨L 1,fun n => hl n ▸ hL n,fun n => ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto₀ (3/4) _ (by norm_num) (hd n) (hL n)
  rw [Real.dist_eq,hl,show dilate f n 0 = f n by simp [dilate]] at h
  norm_num at h
  linarith [hs n]

theorem bounded_stability {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ a b, |f (a+b) - f a - f b| ≤ C) :
    ∃ c : ℝ, (∀ n, Tendsto (dilate f n) atTop (𝓝 (c*n))) ∧
      ∀ n, |f n - c*n| ≤ 3*C :=
  dyadic_stability (g := fun _ => C) (fun _ => by linarith) he

theorem sqrt_stability {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ a b : ℕ, |f (a+b) - f a - f b| ≤ C * Real.sqrt (a+b)) :
    ∃ c : ℝ, (∀ n, Tendsto (dilate f n) atTop (𝓝 (c*n))) ∧
      ∀ n, |f n - c*n| ≤ 3*(C * Real.sqrt n) := by
  apply dyadic_stability (g := fun n => C * Real.sqrt n)
  · intro n
    rw [Nat.cast_add,← mul_assoc,mul_comm (3/2:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  · intro a b
    rw [Nat.cast_add]
    exact he a b

end
end FirstBatch.IV
