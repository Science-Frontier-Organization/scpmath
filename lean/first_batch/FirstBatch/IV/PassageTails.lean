import FirstBatch.IV.StrongLaw

/-! # Uniform passage tails

A single deterministic inequality covers both tails and both ranges
of (7.26)–(7.30). The positive test index uses three quarters of the
deviation. This absorbs the integer rounding error even for a non-strict
tail event. The power loss is four, as in the large-deviation range (7.28).
-/

open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal

namespace FirstBatch.IV
noncomputable section

private lemma root_deviation_aux {s a z x : ℝ}
    (hs : 0 ≤ s) (hz : 1 ≤ z) (ha : z^2 = a) (hx : 1 ≤ x)
    (hd : x*a*z ≤ 2 * |s-a| * (s+a)) :
    x * s^2 ≤ 10000 * |s-a|^4 := by
  have hz₀ : 0 < z := by linarith
  have ha₀ : 0 < a := ha ▸ sq_pos_of_pos hz₀
  let d := |s-a|
  have h₀ : 0 ≤ d := abs_nonneg _
  have h₁ : s ≤ a+d := by unfold d; linarith [le_abs_self (s-a)]
  have h₂ : z ≤ 8*d := by
    by_contra! h
    have h₃ : s+a ≤ 3*a := by nlinarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*d by positivity)
    have h₅ : a*z ≤ x*a*z := by nlinarith [mul_le_mul_of_nonneg_right hx (mul_pos ha₀ hz₀).le]
    change x*a*z ≤ 2*d*(s+a) at hd
    nlinarith [mul_lt_mul_of_pos_right h ha₀]
  have h₆ : s+a ≤ 17*d*z := by
    nlinarith [mul_le_mul_of_nonneg_right h₂ hz₀.le,
      mul_le_mul_of_nonneg_left hz h₀]
  have h₇ : (s+a) * s^2 ≤ (17*d*z)^3 := by
    have hu : s^2 ≤ (s+a)^2 := pow_le_pow_left₀ hs (by linarith) 2
    calc
      _ ≤ (s+a)*(s+a)^2 := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (s+a)^3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h₆ _
  apply le_of_mul_le_mul_right _ (mul_pos ha₀ hz₀)
  change _ ≤ 10000*d^4*(a*z)
  calc
    _ = x*a*z*s^2 := by ring
    _ ≤ 2*d*(s+a)*s^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ ≤ 2*d*(17*d*z)^3 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₇ (by positivity)
    _ = 9826*d^4*(a*z) := by rw [← ha]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma root_deviation {n : ℕ} {a x : ℝ} (ha : 4 ≤ a) (hx : 1 ≤ x)
    (hd : x*a*Real.sqrt a ≤ 2 * |(n:ℝ) - a^2|) :
    x * n ≤ 10000 * |Real.sqrt n - a|^4 := by
  have ha₀ : 0 ≤ a := by linarith
  have hs : 1 ≤ Real.sqrt a := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ a by linarith)
  rw [← Real.sq_sqrt (Nat.cast_nonneg n), sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) ha₀), mul_comm (Real.sqrt n + a),
    ← mul_assoc] at hd
  simpa only [Real.sq_sqrt (Nat.cast_nonneg n)] using
    root_deviation_aux (Real.sqrt_nonneg (n:ℝ)) hs (Real.sq_sqrt ha₀) hx hd

def upperTest (a x : ℝ) := ⌊a^2 + 3/4 * (x*a*Real.sqrt a)⌋₊
def lowerTest (a x : ℝ) := ⌈a^2 - x*a*Real.sqrt a⌉₊

variable {b : ℕ} (U : History b) (hb : 0 < b) {a x μ : ℝ}

/-- Normalized by the drift for the passage-tail calculation. -/
def driftFluct (μ : ℝ) (n : ℕ) :=
  (L U n - μ * Real.sqrt n) / (μ * fourthRoot n)

def passageFluct (μ a : ℝ) :=
  ((passage U hb (μ*a) : ℝ) - a^2) / (a*Real.sqrt a)

lemma fluctuation_test {n : ℕ} (hμ : 0 < μ) (ha : 4 ≤ a) (hx : 1 ≤ x)
    (hn : 0 < n)
    (hd : x*a*Real.sqrt a ≤ 2 * |(n:ℝ) - a^2|)
    (hl : μ * |Real.sqrt n - a| ≤ |L U n - μ * Real.sqrt n|) :
    x / 10000 ≤ |driftFluct U μ n|^4 := by
  have hn' : (0:ℝ) < n := by positivity
  have hr := fourthRoot_pos hn'
  have h₁ := root_deviation ha hx hd
  have h₂ := pow_le_pow_left₀ (by positivity) hl 4
  rw [mul_pow] at h₂
  rw [driftFluct, abs_div, abs_of_pos (mul_pos hμ hr), div_pow, mul_pow,
    fourthRoot_fourth hn'.le, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (pow_nonneg hμ.le 4)]

lemma passage_tail_test (hμ : 0 < μ) (ha : 4 ≤ a) (hx : 1 ≤ x)
    (hv : x ≤ |passageFluct U hb μ a|) :
    (0 < upperTest a x ∧ x / 10000 ≤ |driftFluct U μ (upperTest a x)|^4) ∨
    (0 < lowerTest a x ∧ x / 10000 ≤ |driftFluct U μ (lowerTest a x)|^4) := by
  have ha₀ : 0 < a := by linarith
  have hx₀ : 0 < x := by linarith
  have hz := Real.sqrt_pos.mpr ha₀
  have hz' : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt (show 1 ≤ a by linarith)
  have hgap : 4 ≤ x*a*Real.sqrt a := by
    calc
      4 ≤ a := ha
      _ ≤ x*a := le_mul_of_one_le_left ha₀.le hx
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hz'
  rw [passageFluct, abs_div, abs_of_pos (mul_pos ha₀ hz), le_div_iff₀ (mul_pos ha₀ hz),
    ← mul_assoc, le_abs] at hv
  rcases hv with hv|hv
  · left
    let n := upperTest a x
    have hn : (n:ℝ) ≤ a^2 + 3/4 * (x*a*Real.sqrt a) := Nat.floor_le (by positivity)
    have hn' : a^2 + 3/4 * (x*a*Real.sqrt a) < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have h₁ : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by nlinarith)
    have h₂ : n < passage U hb (μ*a) := by
      exact_mod_cast (show (n:ℝ) < passage U hb (μ*a) by linarith)
    have h₃ := (lt_passage_iff U hb).mp h₂
    have h₄ : a ≤ Real.sqrt n := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    refine ⟨h₁, fluctuation_test U hμ ha hx h₁ ?_ ?_⟩
    · linarith [le_abs_self ((n:ℝ) - a^2)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h₄)]
      linarith [neg_le_abs (L U n - μ * Real.sqrt n)]
  · right
    let n := lowerTest a x
    have hp : 0 < passage U hb (μ*a) :=
      (lt_passage_iff U hb).mpr (by rw [L_zero]; positivity)
    have hp' : (0:ℝ) < passage U hb (μ*a) := by positivity
    have hh : 0 ≤ a^2 - x*a*Real.sqrt a := by linarith
    have hn : a^2 - x*a*Real.sqrt a ≤ (n:ℝ) := Nat.le_ceil _
    have hn' : (n:ℝ) < a^2 - x*a*Real.sqrt a + 1 := Nat.ceil_lt_add_one hh
    have h₂ : passage U hb (μ*a) ≤ n := by
      exact_mod_cast (show (passage U hb (μ*a) : ℝ) ≤ n by linarith)
    have h₁ := hp.trans_le h₂
    have h₃ := (passage_le_iff U hb).mp h₂
    have h₄ : Real.sqrt n ≤ a := (Real.sqrt_le_iff).mpr ⟨ha₀.le, by linarith⟩
    refine ⟨h₁, fluctuation_test U hμ ha hx h₁ ?_ ?_⟩
    · linarith [neg_le_abs ((n:ℝ) - a^2)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h₄)]
      linarith [le_abs_self (L U n - μ * Real.sqrt n)]

theorem passage_tail (hμ : 0 < μ) (ha : 4 ≤ a) (hx : 1 ≤ x)
    {q : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n > 0, (∫ ω : Sample b,
      |driftFluct (history ω) μ n|^(4*q) ∂pointerLaw b) ≤ C) :
    (pointerLaw b).real {ω | x ≤ |passageFluct (history ω) hb μ a|} ≤
      2 * (C * 10000^q) / x^q := by
  let s : ℕ → Set (Sample b) := fun n =>
    {ω | 0 < n ∧ x / 10000 ≤ |driftFluct (history ω) μ n|^4}
  have hx₀ : 0 < x := by linarith
  have hs (n : ℕ) : (pointerLaw b).real (s n) ≤ C / (x/10000)^q := by
    by_cases hn : 0 < n
    · let X := fun ω : Sample b => (driftFluct (history ω) μ n)^4
      have he : ∀ ω, |X ω| = |driftFluct (history ω) μ n|^4 := fun _ => abs_pow _ _
      have hi : Integrable (fun ω => |X ω|^q) (pointerLaw b) := by
        simp_rw [he, ← pow_mul]
        exact adder_integrable b n (fun k =>
          |(Real.log k - μ*Real.sqrt n)/(μ*fourthRoot n)|^(4*q))
      have hm : (∫ ω, |X ω|^q ∂pointerLaw b) ≤ C := by
        simp_rw [he, ← pow_mul]
        exact h n hn
      simpa only [s, hn, true_and, he] using
        raw_moment_markov (X := X) hi (by positivity : 0 < x/10000) hm
    · simp [s,hn]
      positivity
  have hu : {ω : Sample b | x ≤ |passageFluct (history ω) hb μ a|} ⊆
      s (upperTest a x) ∪ s (lowerTest a x) :=
    fun ω hω => passage_tail_test (history ω) hb hμ ha hx hω
  apply (measureReal_mono hu).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add (hs _) (hs _)).trans_eq (by rw [div_pow,div_div_eq_mul_div]; ring)

end
end FirstBatch.IV
