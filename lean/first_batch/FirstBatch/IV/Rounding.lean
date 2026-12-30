import FirstBatch.IV.ClockGrid
import FirstBatch.IV.MergeSlots

/-! # Total rounding and supplementation errors -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot

variable {b n M i j : ℕ} {R : ℝ}

lemma width_le_horizon (b : ℕ) (hi : i ≤ n) :
    width b i + 1 ≤ (horizon b n : ℝ) := by
  unfold width
  linarith [horizon_ge b n,clock_nonneg b i,clock_mono b (Nat.succ_le_succ hi)]

lemma rounded_le (b : ℕ) (hM : 0 < M) (hi : i ≤ n) :
    rounded b M i ≤ horizon b n := by
  have ht : 1/(M:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hM)
  linarith [rounded_upper b hM i,width_le_horizon b hi]

lemma rounded_nonneg (b M i : ℕ) : 0 ≤ rounded b M i := by unfold rounded; positivity

lemma round_product (b : ℕ) (hM : 0 < M) (hi : i ≤ n) (hj : j ≤ n) :
    rounded b M i * rounded b M j ≤ width b i * width b j + 2*(horizon b n:ℝ)/M := by
  have h₁ : rounded b M i - width b i ≤ 1/(M:ℝ) := by linarith [rounded_upper b hM i]
  have h₂ : rounded b M j - width b j ≤ 1/(M:ℝ) := by linarith [rounded_upper b hM j]
  have h₃ := mul_le_mul h₁ (rounded_le b hM hj) (rounded_nonneg _ _ _) (by positivity)
  have h₄ := mul_le_mul h₂ ((rounded_lower b hM i).trans (rounded_le b hM hi))
    (width_nonneg _ _) (by positivity)
  rw [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith

lemma round_total (b n : ℕ) {T : Type*} (A : Finset T) (h : A.card ≤ (n+1)^2) :
    ∑ _i ∈ A, 2*(horizon b n:ℝ) / mesh b n ≤ 2 := by
  have hm : 0 < (mesh b n:ℝ) := by exact_mod_cast mesh_pos b n
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hm]
  have h' : (A.card:ℝ) * horizon b n ≤ mesh b n := by
    exact_mod_cast (Nat.mul_le_mul_right _ h).trans (mesh_area b n)
  linarith

def squareBound (b n : ℕ) : ℝ := 4*(b:ℝ) + b*(1 + Real.log (n+1)) + 2

lemma squareBound_nonneg (b n : ℕ) : 0 ≤ squareBound b n := by
  have h := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  unfold squareBound
  positivity

lemma sum_rounded_sq (hb : 0 < b) (n : ℕ) :
    ∑ i ∈ range (n+1), rounded b (mesh b n) i ^ 2 ≤ squareBound b n := by
  calc
    _ ≤ ∑ i ∈ range (n+1), (width b i ^ 2 + 2*(horizon b n:ℝ)/mesh b n) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [sq,sq]
      exact round_product b (mesh_pos b n) h h
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h := diagonal_total_le hb n
      rw [← sum_div] at h
      have h₁ := round_total b n (range (n+1))
        (by rw [card_range]; exact Nat.le_self_pow (by decide) _)
      unfold squareBound
      linarith

def extraBound (n : ℕ) (R : ℝ) := R^2/4 * (1 + Real.log (n+1)) + 2

lemma extraBound_nonneg (n : ℕ) (R : ℝ) : 0 ≤ extraBound n R := by
  have h := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  unfold extraBound
  positivity

lemma sum_supplement (b n : ℕ) (hR : 0 ≤ R) :
    ∑ e ∈ short b n R, supplement b (rounded b (mesh b n)) e ≤ extraBound n R := by
  have hc : (short b n R).card ≤ (n+1)^2 :=
    (card_le_card (short_subset b n R)).trans (by simpa using Grid.window_card_le 0 (n+1))
  calc
    _ ≤ ∑ e ∈ short b n R, (supplement b (width b) e + 2*(horizon b n:ℝ)/mesh b n) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨h₁,h₂,_⟩ := mem_short.mp he
      have h := round_product b (mesh_pos b n) (h₁.le.trans h₂) h₂
      unfold supplement area
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (exact_supplement b n hR) (round_total b n _ hc)

abbrev padding (b n : ℕ) (R : ℝ) := extra b n R (rounded b (mesh b n))

lemma padding_moment (hb : 0 < b) (n : ℕ) (hR : 0 ≤ R) (k : ℕ) :
    (padding b n R).avg (fun S => (S.card:ℝ)^k) ≤ (extraBound n R + k)^k := by
  let p := occupiedProb ∘ supplement b (rounded b (mesh b n))
  have h : ∑ i ∈ short b n R, (p i:ℝ) ≤ extraBound n R := by
    refine le_trans ?_ (sum_supplement b n hR)
    exact sum_le_sum fun i hi => occupiedProb_le
      (supplement_nonneg hb (rounded_lower b (mesh_pos b n)) hi)
  refine (card_moment p _ k).trans ?_
  exact pow_le_pow_left₀ (add_nonneg (sum_nonneg fun i _ => (p i).property.1)
    (by positivity)) (add_le_add h le_rfl) k

end
end FirstBatch.IV.ClockGrid
