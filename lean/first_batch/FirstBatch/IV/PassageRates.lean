import FirstBatch.IV.PassageStrict

/-! # The two exponents for the tails of the first passage time -/

open MeasureTheory
namespace FirstBatch.IV.Passage
noncomputable section

variable {b q : ℕ} {μ σ a x C : ℝ} (hb : 0 < b)

private lemma convert_large (hx : 1 ≤ x) :
    C * (12/fourthRoot x)^(2*q) = C * 12^(2*q) * x^(-((q:ℝ)/2)) := by
  have hx₀ : 0 ≤ x := by linarith
  have h : fourthRoot x = x ^ (1/4:ℝ) := by
    rw [fourthRoot,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx₀]
    norm_num
  rw [div_pow,h,← Real.rpow_mul_natCast hx₀,Real.rpow_neg hx₀,
    show (1:ℝ)/4 * ↑(2*q) = q/2 by push_cast; ring]
  ring

private lemma convert_small (hx : 1 ≤ x) :
    C * (12/x)^(2*q) = C * 12^(2*q) * x^(-((2*q:ℕ):ℝ)) := by
  rw [div_pow,Real.rpow_neg (show 0 ≤ x by linarith),Real.rpow_natCast]
  ring

theorem positive_small (hμ : 0 < μ) (ha : 2 ≤ a) (hx : 1 ≤ x) (hl : x ≤ Real.sqrt a)
    (hC : 0 ≤ C)
    (hm : ∀ n > 0, (∫ ω : Sample b, |driftFluct (history ω) μ n|^(2*q) ∂pointerLaw b) ≤ C) :
    (pointerLaw b).real {ω | x < passageFluct (history ω) hb μ a} ≤
      C * 12^(2*q) * x^(-((2*q:ℕ):ℝ)) := by
  rw [upper_event hb ha hx,← convert_small hx]
  have hs := (upper_bounds ha hx).2.1
  apply (equation725 hb hμ ha hx hm).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.le))
      (equation726 ha hx hl) _) hC

theorem positive_large (hμ : 0 < μ) (ha : 2 ≤ a) (hx : 1 ≤ x) (hl : Real.sqrt a ≤ x)
    (hC : 0 ≤ C)
    (hm : ∀ n > 0, (∫ ω : Sample b, |driftFluct (history ω) μ n|^(2*q) ∂pointerLaw b) ≤ C) :
    (pointerLaw b).real {ω | x < passageFluct (history ω) hb μ a} ≤
      C * 12^(2*q) * x^(-((q:ℝ)/2)) := by
  rw [upper_event hb ha hx,← convert_large hx]
  have hs := (upper_bounds ha hx).2.1
  obtain ⟨h₁,h₂⟩ := equation727 ha hx hl
  have h₃ : 6/fourthRoot x ≤ 12/fourthRoot x :=
    div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  apply (equation725 hb hμ ha hx hm).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.le))
      (h₁.trans (h₂.trans h₃)) _) hC

theorem negative (hμ : 0 < μ) (ha : 2 ≤ a) (hx : 1 ≤ x)
    (hC : 0 ≤ C)
    (hm : ∀ n > 0, (∫ ω : Sample b, |driftFluct (history ω) μ n|^(2*q) ∂pointerLaw b) ≤ C) :
    (pointerLaw b).real {ω | passageFluct (history ω) hb μ a < -x} ≤
      C * 12^(2*q) * x^(-((2*q:ℕ):ℝ)) := by
  rw [← convert_small hx]
  rcases le_or_gt (a^2-x*a*Real.sqrt a) 0 with hp|hp
  · rw [lower_empty hb ha hp,measureReal_empty]
    positivity
  have hs := (lower_bounds ha hx hp).2.1
  apply (measureReal_mono (lower_event hb ha)).trans
  apply (equation730 hb hμ ha hx hp hm).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.le))
      (ratio_lower ha hx hp) _) hC

/-- Equations (7.28) and the negative tail after (7.30), including the
uniform two-sided consequence. One constant works across the break point. -/
theorem equation728 (hμ : 0 < μ) (hσ : 0 < σ) (h : LogMomentBounds b μ σ) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ≥ 2, ∀ x ≥ 1,
      (x ≤ Real.sqrt a →
        (pointerLaw b).real {ω | x < passageFluct (history ω) hb μ a} ≤
          C * x^(-((2*q:ℕ):ℝ))) ∧
      (Real.sqrt a ≤ x →
        (pointerLaw b).real {ω | x < passageFluct (history ω) hb μ a} ≤
          C * x^(-((q:ℝ)/2))) ∧
      (pointerLaw b).real {ω | passageFluct (history ω) hb μ a < -x} ≤
        C * x^(-((2*q:ℕ):ℝ)) ∧
      (pointerLaw b).real {ω | x < |passageFluct (history ω) hb μ a|} ≤
        2*C * x^(-((q:ℝ)/2)) := by
  obtain ⟨C,hC,hm⟩ := drift_moments hμ hσ h (2*q)
  refine ⟨C*12^(2*q),by positivity,fun a ha x hx => ?_⟩
  have hs := fun hl => positive_small hb hμ ha hx hl hC hm
  have hl := fun h' => positive_large hb hμ ha hx h' hC hm
  have hn := negative hb hμ ha hx hC hm
  refine ⟨hs,hl,hn,?_⟩
  let M := C*12^(2*q)
  have ht : M * x^(-((2*q:ℕ):ℝ)) ≤ M * x^(-((q:ℝ)/2)) := by
    apply mul_le_mul_of_nonneg_left _ (by unfold M; positivity)
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hu : (pointerLaw b).real {ω | x < passageFluct (history ω) hb μ a} ≤
      M * x^(-((q:ℝ)/2)) := by
    rcases le_total x (Real.sqrt a) with h'|h'
    · exact (hs h').trans ht
    · exact hl h'
  have he : {ω : Sample b | x < |passageFluct (history ω) hb μ a|} =
      {ω | x < passageFluct (history ω) hb μ a} ∪
        {ω | passageFluct (history ω) hb μ a < -x} := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union,lt_abs]
    apply or_congr Iff.rfl
    constructor <;> intro h' <;> linarith only [h']
  rw [he]
  apply (measureReal_union_le _ _).trans
  exact (add_le_add hu (hn.trans ht)).trans_eq (by unfold M; ring)

end
end FirstBatch.IV.Passage
