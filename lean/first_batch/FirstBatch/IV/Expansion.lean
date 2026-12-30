import FirstBatch.IV.PowerBounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Independent centered split and the mixed terms in the binomial expansion -/

open Finset

namespace FirstBatch.IV.Grid
noncomputable section

variable {M n a b k j : ℕ} {C : ℝ}

/-- The bound is uniform in both the mesh and the positive integer length. -/
def Growth (k : ℕ) (C : ℝ) :=
  ∀ M : ℕ, 0 < M → ∀ n : ℕ, 0 < n →
    absMoment M n k ≤ C * (Real.sqrt n)^k

lemma Growth.lower (h : Growth k C) (hM : 0 < M) (hn : 0 < n) (hj : j ≤ k) :
    |moment M n j| ≤ (1+C)*(Real.sqrt n)^j :=
  FiniteLaw.power_of_lower (law M n) (fluct M n) (by positivity) hj (h M hM n hn)

def halves (M a b : ℕ) (S : Config) :=
  (pre M a S - mean M a) + (post M a b S - mean M b)

lemma halves_expansion (M a b k : ℕ) :
    (law M (a+b)).avg (fun S => (halves M a b S)^k) =
    ∑ i ∈ range (k+1), (moment M a i * moment M b (k-i)) * (k.choose i:ℝ) := by
  unfold halves
  simp only [add_pow]
  rw [FiniteLaw.avg_sum _ _ (fun i S =>
    ((pre M a S - mean M a)^i * (post M a b S - mean M b)^(k-i)) * (k.choose i:ℝ))]
  refine sum_congr rfl fun i _ => ?_
  rw [FiniteLaw.avg_mul_const]
  exact congrArg (· * (k.choose i:ℝ)) (split_independent M a b
    (fun x => (x-mean M a)^i) (fun y => (y-mean M b)^(k-i)))

lemma mixed_le (h : Growth (k-2) C) (hC : 0 ≤ C)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) {i : ℕ} (hi : 0 < i) (hi' : i < k) :
    moment M a i * moment M b (k-i) ≤ (1+C)^2 * (Real.sqrt (↑(a+b:ℕ):ℝ))^k := by
  by_cases h₁ : i = 1
  · rw [h₁,moment_one,zero_mul]
    positivity
  by_cases h₂ : k-i = 1
  · rw [h₂,moment_one,mul_zero]
    positivity
  have h₃ := h.lower hM ha (show i ≤ k-2 by omega)
  have h₄ := h.lower hM hb (show k-i ≤ k-2 by omega)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ (1+C)*(Real.sqrt a)^i * ((1+C)*(Real.sqrt b)^(k-i)) :=
      mul_le_mul h₃ h₄ (by positivity) (by positivity)
    _ ≤ (1+C)*(Real.sqrt (↑(a+b:ℕ):ℝ))^i *
        ((1+C)*(Real.sqrt (↑(a+b:ℕ):ℝ))^(k-i)) := by gcongr <;> omega
    _ = _ := by rw [mul_mul_mul_comm,← sq,← pow_add,Nat.add_sub_of_le hi'.le]

lemma absMoment_nonneg (M n k : ℕ) : 0 ≤ absMoment M n k :=
  FiniteLaw.avg_nonneg _ fun _ _ => by positivity

lemma halves_moment (hk : Even k) (hk' : 4 ≤ k)
    (h : Growth (k-2) C) (hC : 0 ≤ C)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) :
    (law M (a+b)).avg (fun S => |halves M a b S|^k) ≤
      absMoment M a k + absMoment M b k +
        (2^k * (1+C)^2) * (Real.sqrt (↑(a+b:ℕ):ℝ))^k := by
  let L := (1+C)^2 * (Real.sqrt (↑(a+b:ℕ):ℝ))^k
  have hL : 0 ≤ L := by unfold L; positivity
  simp only [hk.pow_abs]
  rw [halves_expansion]
  calc
    _ ≤ ∑ i ∈ range (k+1), ((if i = k then absMoment M a k else 0) +
        (if i = 0 then absMoment M b k else 0) + L * (k.choose i:ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      by_cases h₁ : i = k
      · simp [h₁,show k ≠ 0 by omega,moment_even hk,hL]
      by_cases h₂ : i = 0
      · simp [h₂,show 0 ≠ k by omega,moment_even hk,hL]
      rw [if_neg h₁,if_neg h₂,zero_add,zero_add]
      exact mul_le_mul_of_nonneg_right (mixed_le h hC hM ha hb (by omega) (by omega))
        (by positivity)
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,Nat.sum_range_choose]
      simp [L]
      ring

lemma fluct_decomposition {S : Config} (h : S ∈ (law M (a+b)).atoms) :
    fluct M (a+b) S = halves M a b S + defectFluct M a b S := by
  unfold fluct halves defectFluct
  rw [split_eq h]
  ring

lemma step_moment (hk : Even k) (hk' : 4 ≤ k)
    (h : Growth (k-2) C) (hC : 0 ≤ C)
    {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ x y : ℝ, |x+y|^k ≤ (5/4)*|x|^k + B*|y|^k)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) :
    absMoment M (a+b) k ≤ (5/4)*(absMoment M a k + absMoment M b k) +
      ((5/4)*(2^k*(1+C)^2) + B*defectBound k) * (Real.sqrt (↑(a+b:ℕ):ℝ))^k := by
  have h₁ : absMoment M (a+b) k ≤
      (law M (a+b)).avg (fun S => (5/4)*|halves M a b S|^k + B*|defectFluct M a b S|^k) := by
    apply FiniteLaw.avg_mono
    intro S hS
    rw [fluct_decomposition hS]
    exact hp _ _
  rw [FiniteLaw.avg_add, FiniteLaw.avg_const_mul, FiniteLaw.avg_const_mul] at h₁
  have h₂ := add_le_add
    (mul_le_mul_of_nonneg_left (halves_moment hk hk' h hC hM ha hb) (by norm_num : (0:ℝ) ≤ 5/4))
    (mul_le_mul_of_nonneg_left (defectFluct_moment hM a b k) hB)
  have h₃ : 1 ≤ Real.sqrt (↑(a+b:ℕ):ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast (show 1 ≤ a+b by omega)
  have h₄ := le_mul_of_one_le_right (mul_nonneg hB (defectBound_nonneg k)) (one_le_pow₀ h₃ (n := k))
  linarith

end
end FirstBatch.IV.Grid
