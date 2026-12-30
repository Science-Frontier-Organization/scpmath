import FirstBatch.IV.Independent
import FirstBatch.IV.PowerBounds

/-! # Raw moment bound for sums of sparse independent discrepancies -/

open Finset
open scoped Classical

namespace FirstBatch.IV.FiniteLaw
noncomputable section

def sumFactor : ℕ → ℝ
  | 0 => 1
  | k+1 => 2^k * (sumFactor k + 1)

lemma sumFactor_nonneg (k : ℕ) : 0 ≤ sumFactor k := by
  induction k with
  | zero => rw [sumFactor]; norm_num
  | succ k ih => rw [sumFactor]; positivity

namespace Independent

variable {Ω ι : Type*} {J : Finset ι} {D : ι → FiniteLaw Ω} {R : FiniteLaw (ι → Ω)}
  (h : Independent D J R) (g : ι → Ω → ℝ) (w : ι → ℝ)

include h

private lemma term {i : ι} (hi : i ∈ J)
    (hg : ∀ i ∈ J, ∀ x ∈ (D i).atoms, 0 ≤ g i x)
    (k : ℕ) (h₁ : (D i).avg (g i) ≤ w i)
    (h₂ : (D i).avg (fun x => (g i x)^(k+1)) ≤ w i) :
    R.avg (fun x => g i (x i) * (∑ j ∈ J, g j (x j))^k) ≤
      w i * (2^k * (R.avg (fun x => (∑ j ∈ J, g j (x j))^k) + 1)) := by
  let K := J.erase i
  let F (x : ι → Ω) := ∑ j ∈ J, g j (x j)
  let T (x : ι → Ω) := ∑ j ∈ K, g j (x j)
  have h₀ (x) (hx : x ∈ R.atoms) (j) (hj : j ∈ J) : 0 ≤ g j (x j) :=
    hg j hj _ (h.support _ hx j hj)
  have ht (x) (hx : x ∈ R.atoms) : 0 ≤ T x :=
    sum_nonneg fun j hj => h₀ x hx j (mem_erase.mp hj).2
  have hf (x) : F x = T x + g i (x i) := (sum_erase_add _ _ hi).symm
  have ht' : R.avg (fun x => T x ^ k) ≤ R.avg (fun x => F x ^ k) := by
    exact R.avg_mono fun x hx => pow_le_pow_left₀ (ht _ hx)
      (by rw [hf]; exact le_add_of_nonneg_right (h₀ x hx i hi)) _
  have h₃ (x) (hx : x ∈ R.atoms) :
      g i (x i) * (F x)^k ≤ 2^k * (g i (x i) * (T x)^k + g i (x i)^(k+1)) := by
    have hz := h₀ x hx i hi
    have he := abs_add_pow_le (T x) (g i (x i)) k
    rw [abs_of_nonneg (add_nonneg (ht _ hx) hz),abs_of_nonneg (ht _ hx),abs_of_nonneg hz] at he
    rw [pow_succ' (g i (x i)),← mul_add,mul_left_comm,hf]
    exact mul_le_mul_of_nonneg_left he hz
  refine (R.avg_mono h₃).trans ?_
  rw [avg_const_mul,avg_add,h.marginal hi (fun y => g i y ^ (k+1))]
  have h₄ : R.avg (fun x => g i (x i) * (T x)^k) =
      (D i).avg (g i) * R.avg (fun x => T x^k) :=
    h.factor_sum hi (erase_subset _ _) (not_mem_erase _ _) (g i) g (· ^ k)
  have hp := (D i).avg_nonneg (hg i hi)
  have hv : 0 ≤ R.avg (fun x => T x^k) :=
    R.avg_nonneg fun x hx => pow_nonneg (ht _ hx) _
  rw [h₄,mul_left_comm (w i),mul_add (w i),mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul h₁ ht' hv (hp.trans h₁)) h₂)
    (by positivity)

theorem sum_moment (hg : ∀ i ∈ J, ∀ x ∈ (D i).atoms, 0 ≤ g i x)
    (hw : ∀ i ∈ J, 0 ≤ w i) (k : ℕ)
    (hm : ∀ i ∈ J, ∀ j : ℕ, 1 ≤ j → j ≤ k → (D i).avg (fun x => (g i x)^j) ≤ w i) :
    R.avg (fun x => (∑ i ∈ J, g i (x i))^k) ≤ sumFactor k * (1 + ∑ i ∈ J, w i)^k := by
  let B := ∑ i ∈ J, w i
  have hb : 0 ≤ B := sum_nonneg hw
  induction k with
  | zero => simp [sumFactor]
  | succ k ih =>
    have hi := ih (fun i h j h' hj => hm i h j h' (Nat.le_succ_of_le hj))
    simp only [pow_succ']
    conv_lhs => enter [2,x]; rw [sum_mul]
    rw [avg_sum R J (fun i x => g i (x i) * (∑ j ∈ J, g j (x j))^k)]
    have hh (i) (hi : i ∈ J) := h.term g w hi hg k
      (by simpa using hm i hi 1 (by omega) (by omega)) (hm i hi (k+1) (by omega) le_rfl)
    refine (sum_le_sum hh).trans ?_
    rw [← sum_mul,sumFactor]
    have h₅ : 1 ≤ (1+B)^k := one_le_pow₀ (by linarith)
    have h₆ := sumFactor_nonneg k
    change B * (2^k * (_ + 1)) ≤ 2^k * (sumFactor k + 1) * ((1+B)*(1+B)^k)
    calc
      _ ≤ (1+B) * (2^k * (sumFactor k * (1+B)^k + (1+B)^k)) := by
        refine le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hi h₅) (by positivity : (0:ℝ) ≤ 2^k)) hb) ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end Independent
end
end FirstBatch.IV.FiniteLaw
