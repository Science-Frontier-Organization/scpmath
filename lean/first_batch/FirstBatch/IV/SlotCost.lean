import FirstBatch.IV.SlotLaw
import FirstBatch.IV.MultiHit
import FirstBatch.IV.ArrayMoments

/-! # Every integer moment of the unmatched cost in a slot -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Slot
noncomputable section

variable {i j k : ℕ} {A : Finset ℕ}

def miss (A : Finset ℕ) (x : Draw) : ℝ :=
  if x.1.card ≠ 1 ∧ pick x ∈ A then 1 else 0

def cost (A : Finset ℕ) (x : Draw) := miss A x + crowd x.1

def costFactor (k : ℕ) : ℝ := 2^k * (1 + crowdFactor k)

def costMax (k : ℕ) := ∑ j ∈ range (k+1), costFactor j

lemma miss_nonneg (A : Finset ℕ) (x : Draw) : 0 ≤ miss A x := by
  unfold miss
  split <;> norm_num

lemma cost_nonneg (A : Finset ℕ) (x : Draw) : 0 ≤ cost A x :=
  add_nonneg (miss_nonneg _ _) (crowd_nonneg _)

lemma costFactor_nonneg (k : ℕ) : 0 ≤ costFactor k := by
  have := crowdFactor_nonneg k
  unfold costFactor
  positivity

lemma costMax_nonneg (k : ℕ) : 0 ≤ costMax k := sum_nonneg fun _ _ => costFactor_nonneg _

lemma pick_short (hi : 0 < i) (hA : A ⊆ range i) (B : Finset ℕ) (hB : B ⊆ range i) :
    (draw hi hA).avg (fun x => if pick x ∈ B then 1 else 0) = rate i B := by
  have he (x : Draw) : (if pick x ∈ B then (1:ℝ) else 0) =
      ∑ j ∈ B, if pick x = j then 1 else 0 := by simp
  simp_rw [he]
  rw [FiniteLaw.avg_sum _ _ (fun j x => if pick x = j then 1 else 0)]
  rw [rate,← mul_one_div,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun j hj => pick_uniform hi hA (hB hj)

lemma miss_eq (hi : 0 < i) (hA : A ⊆ range i) :
    (draw hi hA).avg (miss A) = rate i A - ∑ j ∈ A, single i A j := by
  rw [sum_single i (Subset.refl A),← pick_short hi hA A hA]
  have hs : (draw hi hA).avg (fun x => if x.1.card = 1 then 0 else 1) = remaining i A :=
    FiniteLaw.avg_pair_fst (occ i A) (residual hi hA) (fun S => if S.card = 1 then 0 else 1)
  rw [← hs,← (draw hi hA).avg_const 1,← FiniteLaw.avg_sub,← FiniteLaw.avg_sub]
  apply FiniteLaw.avg_congr
  intro x hx
  have ht := (bits_atoms _).mp ((FiniteLaw.mem_pair _ _).mp hx).1
  by_cases h : x.1.card = 1
  · have hp : pick x ∈ A := ht (by rw [pick_single h]; exact mem_singleton_self _)
    simp [miss,h,hp]
  · simp [miss,h]

lemma miss_le (hi : 0 < i) (hA : A ⊆ range i) :
    (draw hi hA).avg (miss A) ≤ (rate i A)^2 := by
  rw [miss_eq]
  have h : (rate i A)*(1-rate i A) ≤ ∑ j ∈ A, single i A j := by
    calc
      _ = ∑ _j ∈ A, (1-rate i A)/i := by
        rw [sum_const,nsmul_eq_mul,rate]
        ring
      _ ≤ _ := sum_le_sum fun j hj => single_ge i hj
  linarith

lemma miss_pow (A : Finset ℕ) (x : Draw) (hk : 0 < k) : miss A x ^ k = miss A x := by
  unfold miss
  split <;> simp [zero_pow hk.ne']

/-- The coefficient does not depend on the row or its number of short targets. -/
theorem cost_moment (hi : 0 < i) (hA : A ⊆ range i) (hk : 0 < k) :
    (draw hi hA).avg (fun x => cost A x ^ k) ≤ costFactor k * (rate i A)^2 := by
  have h₀ (x : Draw) : cost A x ^ k ≤ (2:ℝ)^k * (miss A x + crowd x.1^k) := by
    have h := abs_add_pow_le (miss A x) (crowd x.1) k
    rw [abs_of_nonneg (add_nonneg (miss_nonneg A x) (crowd_nonneg x.1)),abs_of_nonneg (miss_nonneg _ _),
      abs_of_nonneg (crowd_nonneg _),miss_pow _ _ hk] at h
    exact h
  have h₁ : (draw hi hA).avg (fun x => crowd x.1^k) ≤ crowdFactor k * (rate i A)^2 :=
    le_trans (le_of_eq (FiniteLaw.avg_pair_fst (occ i A) (residual hi hA)
      (fun S => crowd S^k))) (crowd_moment _ (sum_chance i A) (rate_le hi hA) hk)
  refine (FiniteLaw.avg_mono _ fun x _ => h₀ x).trans ?_
  rw [FiniteLaw.avg_const_mul,FiniteLaw.avg_add,costFactor,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (miss_le hi hA) h₁) (by positivity)

lemma cost_moment_le (hi : 0 < i) (hA : A ⊆ range i) (hj : 0 < j) (hk : j ≤ k) :
    (draw hi hA).avg (fun x => cost A x ^ j) ≤ costMax k * (rate i A)^2 := by
  refine (cost_moment hi hA hj).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact single_le_sum (fun l (_ : l ∈ range (k+1)) => costFactor_nonneg l)
    (mem_range.mpr (by omega))

end
end FirstBatch.IV.Slot
