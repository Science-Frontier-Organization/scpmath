import FirstBatch.IV.PassageRatio
import FirstBatch.IV.TailMoments

/-! # Section 7.4. One-sided bounds with the manuscript's rounding conventions -/

open MeasureTheory
namespace FirstBatch.IV.Passage
noncomputable section

variable {b p n : ℕ} {μ a x C : ℝ} (hb : 0 < b)

/-- The common Markov step in (7.25) and (7.30). -/
lemma comparison (hμ : 0 < μ) (hn : 0 < n) (hd : 0 < |Real.sqrt n - a|)
    (hm : (∫ ω : Sample b, |driftFluct (history ω) μ n|^p ∂pointerLaw b) ≤ C)
    (S : Set (Sample b))
    (h : ∀ ω ∈ S, μ * |Real.sqrt n - a| ≤ |L (history ω) n - μ * Real.sqrt n|) :
    (pointerLaw b).real S ≤ C * (fourthRoot n / |Real.sqrt n - a|)^p := by
  have h₀ := fourthRoot_pos (show 0 < (n:ℝ) by positivity)
  let X := fun ω : Sample b => driftFluct (history ω) μ n
  have hi : Integrable (fun ω => |X ω|^p) (pointerLaw b) :=
    adder_integrable b n (fun k => |(Real.log k - μ*Real.sqrt n)/(μ*fourthRoot n)|^p)
  have he : S ⊆ {ω | |Real.sqrt n - a| / fourthRoot n ≤ |X ω|} := by
    intro ω hω
    change _ ≤ |driftFluct (history ω) μ n|
    rw [driftFluct,abs_div,abs_of_pos (mul_pos hμ h₀),
      div_le_div_iff₀ h₀ (mul_pos hμ h₀)]
    linarith only [mul_le_mul_of_nonneg_right (h ω hω) h₀.le]
  refine (measureReal_mono he).trans ((raw_moment_markov hi (div_pos hd h₀) hm).trans_eq ?_)
  rw [div_pow,div_pow,div_div_eq_mul_div,mul_div_assoc]

theorem equation725 (hμ : 0 < μ) (ha : 2 ≤ a) (hx : 1 ≤ x)
    (hm : ∀ n > 0, (∫ ω : Sample b, |driftFluct (history ω) μ n|^p ∂pointerLaw b) ≤ C) :
    (pointerLaw b).real {ω | upper a x < passage (history ω) hb (μ*a)} ≤
      C * (fourthRoot (upper a x) / (Real.sqrt (upper a x) - a))^p := by
  obtain ⟨hn,hs,_⟩ := upper_bounds ha hx
  have hd : 0 < |Real.sqrt (upper a x) - a| := abs_pos.mpr (sub_ne_zero.mpr hs.ne')
  rw [← abs_of_pos (sub_pos.mpr hs)]
  apply comparison hμ hn hd (hm _ hn)
  intro ω hω
  have he := (lt_passage_iff (history ω) hb).mp hω
  rw [abs_of_pos (sub_pos.mpr hs)]
  linarith [neg_le_abs (L (history ω) (upper a x) - μ*Real.sqrt (upper a x))]

theorem equation730 (hμ : 0 < μ) (ha : 2 ≤ a) (hx : 1 ≤ x)
    (hp : 0 < a^2 - x*a*Real.sqrt a)
    (hm : ∀ n > 0, (∫ ω : Sample b, |driftFluct (history ω) μ n|^p ∂pointerLaw b) ≤ C) :
    (pointerLaw b).real {ω | passage (history ω) hb (μ*a) ≤ lowerTest a x} ≤
      C * (fourthRoot (lowerTest a x) / (a - Real.sqrt (lowerTest a x)))^p := by
  obtain ⟨hn,hs,_⟩ := lower_bounds ha hx hp
  have hd : 0 < |Real.sqrt (lowerTest a x) - a| := abs_pos.mpr (sub_ne_zero.mpr hs.ne)
  rw [← abs_of_pos (sub_pos.mpr hs),abs_sub_comm a]
  apply comparison hμ hn hd (hm _ hn)
  intro ω hω
  have he := (passage_le_iff (history ω) hb).mp hω
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hs)]
  linarith [le_abs_self (L (history ω) (lowerTest a x) - μ*Real.sqrt (lowerTest a x))]

theorem upper_event (ha : 2 ≤ a) (hx : 1 ≤ x) :
    {ω : Sample b | x < passageFluct (history ω) hb μ a} =
      {ω | upper a x < passage (history ω) hb (μ*a)} := by
  have ha₀ : 0 < a := by linarith
  have hx₀ : 0 < x := by linarith
  ext ω
  simp only [Set.mem_setOf_eq,passageFluct,upper]
  rw [lt_div_iff₀ (by positivity),Nat.floor_lt (by positivity)]
  constructor <;> intro h <;> linarith

theorem lower_event (ha : 2 ≤ a) :
    {ω : Sample b | passageFluct (history ω) hb μ a < -x} ⊆
      {ω | passage (history ω) hb (μ*a) ≤ lowerTest a x} := by
  have ha₀ : 0 < a := by linarith
  intro ω hω
  rw [Set.mem_setOf_eq,passageFluct,div_lt_iff₀ (by positivity)] at hω
  have h : a^2 - x*a*Real.sqrt a ≤ (lowerTest a x:ℝ) := Nat.le_ceil _
  exact_mod_cast (show (passage (history ω) hb (μ*a) : ℝ) ≤ lowerTest a x by linarith)

theorem lower_empty (ha : 2 ≤ a) (hp : a^2 - x*a*Real.sqrt a ≤ 0) :
    {ω : Sample b | passageFluct (history ω) hb μ a < -x} = ∅ := by
  have ha₀ : 0 < a := by linarith
  ext ω
  rw [Set.mem_empty_iff_false,iff_false]
  intro hω
  rw [Set.mem_setOf_eq,passageFluct,div_lt_iff₀ (by positivity)] at hω
  linarith [Nat.cast_nonneg (α := ℝ) (passage (history ω) hb (μ*a))]

end
end FirstBatch.IV.Passage
