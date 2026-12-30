import FirstBatch.II.Binomial
import FirstBatch.II.Moments

/-!
# Random access upper bound, part IV

An explicit common additive constant for both models. The proof covers
every positive k, including the small and zero-error cases.
-/

namespace FirstBatch.II
open Real
noncomputable section

variable {ε : ℝ} {k t b : ℕ}

def overhead (ε : ℝ) := 12 + slope ε / log 2 + ε⁻¹

def budget (ε : ℝ) (k : ℕ) :=
  rate ε * k + 6 + 5 * log₂ (k+1) + slope ε / log 2

theorem log₂_lower (hk : 0 < k) : 1 ≤ log₂ (k+1) := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact (one_le_div log_two_pos).mpr (log_le_log (by norm_num) (by linarith))

theorem budget_pos (he : 0 < ε) (he' : ε < 1/2) (hk : 0 < k) : 0 ≤ budget ε k := by
  have a := mul_nonneg (rate_pos he').le (Nat.cast_nonneg (α := ℝ) k)
  have h := (div_pos (slope_pos he he') log_two_pos).le
  unfold budget
  linarith [log₂_lower hk]

theorem budget_enough (h : budget ε k ≤ b) :
    (2:ℝ)^k * baseMass ε k * exp (slope ε) * (2:ℝ)^6 * (k+1:ℝ)^5 ≤ (2:ℝ)^b := by
  have hm : 0 < baseMass ε k := exp_pos _
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  simp only [log_pow,baseMass,log_exp,Nat.cast_ofNat]
  have g := mul_le_mul_of_nonneg_right h log_two_pos.le
  unfold budget log₂ at g
  rw [add_mul,add_mul,add_mul,mul_right_comm (rate ε),rate_mul,
    div_mul_cancel₀ _ log_two_pos.ne',mul_assoc (5:ℝ),div_mul_cancel₀ _ log_two_pos.ne'] at g
  linarith

theorem budget_gain (h : budget ε k ≤ b)
    (vol : 1 ≤ (k.choose t : ℝ) * ((k:ℝ)+1)^2 * baseMass ε k * exp (slope ε)) :
    4*((k:ℝ)+1) ≤ 2^b * gain k t := by
  calc
    _ ≤ 4*((k:ℝ)+1) * ((k.choose t : ℝ) * ((k:ℝ)+1)^2 * baseMass ε k * exp (slope ε)) :=
      le_mul_of_one_le_right (by positivity) vol
    _ = ((2:ℝ)^k * baseMass ε k * exp (slope ε) * (2:ℝ)^6 * (k+1:ℝ)^5) * gain k t := by
      unfold gain tilt
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (budget_enough h) (by unfold gain tilt; positivity)

theorem budget_size (hk : 0 < k) (h : budget ε k ≤ b)
    (vol : 1 ≤ (k.choose t : ℝ) * ((k:ℝ)+1)^2 * baseMass ε k * exp (slope ε)) :
    (2:ℝ)^k * k < exp (2^b * gain k t) := by
  have g : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  apply (log_lt_iff_lt_exp (by positivity)).mp
  rw [log_mul (by positivity) g.ne',log_pow]
  have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) g.le
  linarith [log_le_sub_one_of_pos g, budget_gain h vol]

theorem index_random_upper (he : 0 ≤ ε) (he' : ε < 1/2) (hk : 0 < k) (coins : Coins) :
    ∃ b, Random coins ε (indexTask k) b ∧
      (b : ℝ) ≤ rate ε * k + overhead ε * log₂ (k+1) := by
  have len := log₂_lower hk
  rcases he.eq_or_lt with rfl | he
  · refine ⟨k,(index_exact k).random le_rfl coins,?_⟩
    simp [overhead,slope]
    linarith
  have hsl := div_pos (slope_pos he he') log_two_pos
  have heinv := inv_pos.mpr he
  have hm := mul_le_mul_of_nonneg_left len (by unfold overhead; linarith : 0 ≤ overhead ε)
  rw [mul_one] at hm
  by_cases big : 1 < (k:ℝ)*ε
  · obtain ⟨t,ht,vol⟩ := radius_exists he he' big
    have b := Nat.le_ceil (budget ε k)
    refine ⟨⌈budget ε k⌉₊, exists_code he he' hk ht (budget_size hk b vol) coins,?_⟩
    have hceil := Nat.ceil_lt_add_one (budget_pos he he' hk)
    have slack := mul_le_mul_of_nonneg_left len (show 0 ≤ 7 + slope ε / log 2 by linarith)
    have pinv := mul_nonneg heinv.le (show 0 ≤ log₂ (k+1) by linarith)
    unfold budget at hceil ⊢
    unfold overhead
    linarith
  · refine ⟨k,(index_exact k).random he.le coins,?_⟩
    have small : (k:ℝ) ≤ ε⁻¹ := by rw [← one_div]; exact (le_div_iff₀ he).mpr (le_of_not_gt big)
    have hz := mul_nonneg (rate_pos he').le (Nat.cast_nonneg (α := ℝ) k)
    unfold overhead at hm ⊢
    linarith

/-- Equation (2) for any locally equivalent task. -/
theorem SameCost.random_bounds {X Y : Type} {F : Task X Y}
    (h : SameCost F (indexTask k)) (hk : 0 < k)
    (he : 0 ≤ ε) (he' : ε < 1/2) (coins : Coins) :
    rate ε * k ≤ (Rcost coins ε F : ℝ) ∧
    (Rcost coins ε F : ℝ) ≤ rate ε * k + overhead ε * log₂ (k+1) := by
  obtain ⟨b,hb,hb'⟩ := index_random_upper he he' hk coins
  rw [h.random_eq coins ε]
  exact ⟨index_random_lower he he' (minCost.spec ⟨b,hb⟩),
    (Nat.cast_le.mpr (minCost.le hb)).trans hb'⟩

end
end FirstBatch.II
