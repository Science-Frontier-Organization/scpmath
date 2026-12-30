import FirstBatch.IV.WienerNoise

/-! # Midpoint refinement of Gaussian increments

Each increment is split into two half-increments with opposite Gaussian
bridge corrections. The two children add to the parent identically, and
the new coefficient vectors are mutually orthogonal with half the variance.
Keeping all nonnegative cell indices simplifies the last endpoint t = 1. -/

namespace FirstBatch.IV.Wiener
open MeasureTheory Finset Real Grid
noncomputable section

def mesh (n : ℕ) : ℝ := (1/2 : ℝ)^n
def amplitude (n : ℕ) : ℝ := √(mesh n) / 2

lemma mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

lemma mesh_succ (n : ℕ) : mesh (n+1) = mesh n / 2 := by
  rw [mesh,mesh,pow_succ]
  ring

lemma amplitude_sq (n : ℕ) : amplitude n ^ 2 = mesh n / 4 := by
  rw [amplitude,div_pow,sq_sqrt (mesh_pos n).le]
  norm_num

def increment : ℕ → ℕ → Vec
  | 0,k => Finsupp.single (0,k) 1
  | n+1,k => (1/2 : ℝ) • increment n (k/2) +
      Finsupp.single (n+1,k/2) (if k%2=0 then amplitude n else -amplitude n)

lemma increment_future (n k m j : ℕ) (h : n < m) : increment n k (m,j) = 0 := by
  induction n generalizing k with
  | zero =>
    rw [increment,Finsupp.single_apply,if_neg (by simp; omega)]
  | succ n ih =>
    rw [increment,Finsupp.add_apply,Finsupp.smul_apply,ih _ (by omega),
      Finsupp.single_apply,if_neg (by simp; omega),smul_zero,add_zero]

lemma increment_refine (n k : ℕ) :
    increment (n+1) (2*k) + increment (n+1) (2*k+1) = increment n k := by
  rw [increment,increment,show 2*k/2=k by omega,show (2*k+1)/2=k by omega,
    if_pos (by omega),if_neg (by omega),Finsupp.single_neg,add_add_add_comm,
    add_neg_cancel,add_zero,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

lemma cov_step (n k j : ℕ) (a b : ℝ) :
    cov ((1/2 : ℝ) • increment n k + Finsupp.single (n+1,k) a)
      ((1/2 : ℝ) • increment n j + Finsupp.single (n+1,j) b) =
    cov (increment n k) (increment n j) / 4 + if k = j then a*b else 0 := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    cov_single_left,cov_single_right,increment_future n _ (n+1) _ (by omega),
    Finsupp.single_apply,Prod.mk.injEq,true_and]
  by_cases h : k = j
  · subst j
    simp
    ring
  · simp [h,Ne.symm h]
    ring

lemma increment_cov (n k j : ℕ) :
    cov (increment n k) (increment n j) = if k = j then mesh n else 0 := by
  induction n generalizing k j with
  | zero =>
    simp only [increment,cov_single_left,Finsupp.single_apply,Prod.mk.injEq,true_and,
      mesh,pow_zero,one_mul]
    split_ifs <;> first | rfl | omega
  | succ n ih =>
    rw [increment,increment,cov_step,ih,mesh_succ]
    split_ifs <;> first | omega | nlinarith only [amplitude_sq n]

lemma increment_distribution (n k : ℕ) :
    law.map (fun ω => noise ω (increment n k)) = normal (mesh n) := by
  rw [noise_distribution,increment_cov,if_pos rfl]

def prefixVec (n k : ℕ) : Vec := ∑ j ∈ range k, increment n j

@[simp] lemma prefixVec_zero (n : ℕ) : prefixVec n 0 = 0 := by simp [prefixVec]

lemma prefixVec_succ (n k : ℕ) : prefixVec n (k+1) = prefixVec n k + increment n k :=
  Finset.sum_range_succ _ _

lemma prefixVec_refine (n k : ℕ) : prefixVec (n+1) (2*k) = prefixVec n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2 = 2*k+1+1 by omega,prefixVec_succ,prefixVec_succ,ih,
      add_assoc,increment_refine,prefixVec_succ]

lemma prefixVec_cov_of_le (n : ℕ) {k j : ℕ} (h : k ≤ j) :
    cov (prefixVec n k) (prefixVec n j) = k * mesh n := by
  unfold prefixVec
  rw [map_sum cov,LinearMap.sum_apply]
  have he (i : ℕ) (hi : i ∈ range k) :
      cov (increment n i) (∑ u ∈ range j, increment n u) = mesh n := by
    rw [map_sum]
    simp only [increment_cov]
    exact Finset.sum_ite_eq _ _ _ |>.trans (if_pos (mem_range.mpr ((mem_range.mp hi).trans_le h)))
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

lemma prefixVec_cov (n k j : ℕ) :
    cov (prefixVec n k) (prefixVec n j) = (min k j : ℕ) * mesh n := by
  rcases le_total k j with h|h
  · rw [prefixVec_cov_of_le n h,min_eq_left h]
  · rw [cov_symm,prefixVec_cov_of_le n h,min_eq_right h]

end
end FirstBatch.IV.Wiener
