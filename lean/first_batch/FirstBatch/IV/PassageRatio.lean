import FirstBatch.IV.PassageTails

/-! # Section 7.4. The precise floor and ceiling tests in the paper

Here a ≥ 2. The strict upper tail permits the exact floor of (7.24).
The positive and negative tails have the same small-deviation estimate.
-/

open MeasureTheory
namespace FirstBatch.IV.Passage
noncomputable section

variable {a x : ℝ} {n : ℕ}

def upper (a x : ℝ) := ⌊a^2 + x*a*Real.sqrt a⌋₊

theorem gap (ha : 2 ≤ a) (hx : 1 ≤ x) : 2 ≤ x*a*Real.sqrt a := by
  have h₁ : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt (show 1 ≤ a by linarith)
  calc
    2 ≤ a := ha
    _ ≤ x*a := le_mul_of_one_le_left (by linarith) hx
    _ ≤ x*a*Real.sqrt a := le_mul_of_one_le_right (by positivity) h₁

theorem upper_bounds (ha : 2 ≤ a) (hx : 1 ≤ x) :
    0 < upper a x ∧ a < Real.sqrt (upper a x) ∧
    x*a*Real.sqrt a ≤ 2*((upper a x:ℝ) - a^2) ∧
    (upper a x:ℝ) ≤ a^2 + x*a*Real.sqrt a := by
  have hg := gap ha hx
  have h₀ : a^2 + x*a*Real.sqrt a < (upper a x:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : a^2 < (upper a x:ℝ) := by linarith
  have h₂ : 0 < upper a x := by exact_mod_cast (sq_nonneg a).trans_lt h₁
  refine ⟨h₂,?_,by linarith,Nat.floor_le (by positivity)⟩
  by_contra! h
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (upper a x)),Real.sqrt_nonneg (upper a x)]

theorem lower_bounds (ha : 2 ≤ a) (hx : 1 ≤ x) (h : 0 < a^2 - x*a*Real.sqrt a) :
    0 < lowerTest a x ∧ Real.sqrt (lowerTest a x) < a ∧
    x*a*Real.sqrt a ≤ 2*(a^2 - (lowerTest a x:ℝ)) := by
  have hg := gap ha hx
  have h₀ : (lowerTest a x:ℝ) < a^2 - x*a*Real.sqrt a + 1 :=
    Nat.ceil_lt_add_one h.le
  refine ⟨Nat.ceil_pos.mpr h,?_,by linarith⟩
  by_contra! h₁
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (lowerTest a x))]

lemma ratio_small (ha : 2 ≤ a) (hx : 1 ≤ x)
    (hd : x*a*Real.sqrt a ≤ 2*|(n:ℝ) - a^2|) (hu : (n:ℝ) ≤ 2*a^2) :
    fourthRoot n / |Real.sqrt n - a| ≤ 12/x := by
  have ha₀ : 0 < a := by linarith
  have hx₀ : 0 < x := by linarith
  have hs₀ := Real.sqrt_nonneg (n:ℝ)
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs' : Real.sqrt n ≤ 2*a := by nlinarith
  have hz := Real.sq_sqrt ha₀.le
  have ht : fourthRoot n ≤ 2*Real.sqrt a := by
    rw [fourthRoot,Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith⟩
  have he : |(n:ℝ) - a^2| = |Real.sqrt n - a| * (Real.sqrt n + a) := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt n + a by positivity),← abs_mul,
      mul_comm (Real.sqrt n - a),← sq_sub_sq,hs]
  rw [he] at hd
  have hd' : 0 < |Real.sqrt n - a| := by
    apply lt_of_le_of_ne (abs_nonneg _)
    intro h
    rw [← h] at hd
    linarith [show 0 < x*a*Real.sqrt a by positivity]
  rw [div_le_div_iff₀ hd' hx₀]
  apply le_of_mul_le_mul_right _ ha₀
  have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ x*a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show Real.sqrt n + a ≤ 3*a by linarith)
    (abs_nonneg (Real.sqrt n - a))
  linarith only [h₁,h₂,hd]

/-- Equation (7.26). -/
theorem equation726 (ha : 2 ≤ a) (hx : 1 ≤ x) (hl : x ≤ Real.sqrt a) :
    fourthRoot (upper a x) / (Real.sqrt (upper a x) - a) ≤ 12/x := by
  obtain ⟨_,hs,hd,hu⟩ := upper_bounds ha hx
  have h₁ := mul_le_mul_of_nonneg_right hl (show 0 ≤ a*Real.sqrt a by positivity)
  have h₂ : a * (Real.sqrt a)^2 = a*a := by rw [Real.sq_sqrt (by linarith)]
  have hh : (upper a x:ℝ) ≤ 2*a^2 := by linarith only [hu,h₁,h₂]
  simpa only [abs_of_pos (sub_pos.mpr hs)] using
    ratio_small ha hx (hd.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))) hh

/-- The ratio after (7.30), at the ceiling prescribed in (7.29). -/
theorem ratio_lower (ha : 2 ≤ a) (hx : 1 ≤ x) (h : 0 < a^2 - x*a*Real.sqrt a) :
    fourthRoot (lowerTest a x) / (a - Real.sqrt (lowerTest a x)) ≤ 12/x := by
  obtain ⟨_,hs,hd⟩ := lower_bounds ha hx h
  have h₁ : x*a*Real.sqrt a ≤ 2*|(lowerTest a x:ℝ) - a^2| := by
    rw [abs_sub_comm]
    exact hd.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have h₂ := ratio_small ha hx h₁ (by nlinarith [gap ha hx])
  rwa [abs_sub_comm,abs_of_pos (sub_pos.mpr hs)] at h₂

/-- Both comparisons of (7.27), with explicit constant 6. -/
theorem equation727 (ha : 2 ≤ a) (hx : 1 ≤ x) (hl : Real.sqrt a ≤ x) :
    fourthRoot (upper a x) / (Real.sqrt (upper a x) - a) ≤ 6/fourthRoot (upper a x) ∧
    6/fourthRoot (upper a x) ≤ 6/fourthRoot x := by
  let n := upper a x
  obtain ⟨hn,hs,hd,_⟩ := upper_bounds ha hx
  have ha₀ : 0 < a := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hl (show 0 ≤ a*Real.sqrt a by positivity)
  have h₂ : a * (Real.sqrt a)^2 = a*a := by rw [Real.sq_sqrt (by linarith)]
  have h₃ : 3*a^2 ≤ 2*(n:ℝ) := by linarith only [hd,h₁,h₂]
  have h₄ : 6*a ≤ 5*Real.sqrt n := by
    have := Real.sq_sqrt (Nat.cast_nonneg n)
    have := Real.sqrt_nonneg (n:ℝ)
    nlinarith
  have h₅ : 0 < fourthRoot n := fourthRoot_pos (by positivity)
  have h₆ : x ≤ (n:ℝ) := by
    have he := mul_le_mul_of_nonneg_left (gap ha le_rfl) (show 0 ≤ x by linarith)
    linarith [sq_nonneg a]
  constructor
  · rw [div_le_div_iff₀ (sub_pos.mpr hs) h₅,← sq,fourthRoot,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    linarith
  · exact div_le_div_of_nonneg_left (by norm_num) (fourthRoot_pos (by linarith))
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h₆))

end
end FirstBatch.IV.Passage
