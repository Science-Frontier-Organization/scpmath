import FirstBatch.V.ReviewRound

/-! # The two sources of bias under a hard cap -/

namespace FirstBatch.V
open MeasureTheory Real
open scoped Classical
noncomputable section

theorem eq521 (P : Measure Case) [IsProbabilityMeasure P] (D : Cap) :
    target P - lowerMean D P =
      (∫ x in {x : Case | 0 < x.1 ∧ D.getD x.1 < x.1}, outcome x ∂P) +
      (∫ x in {x : Case | x.1 = 0}, outcome x ∂P) ∧
    target P - lowerMean D P ≤ mass D (marginal P) := by
  have hi := bounded_int (μ := P) measurable_outcome outcome_range
  have hj := bounded_int (μ := P) (measurable_visible D) (visible_range D)
  have h₁ : MeasurableSet {x : Case | 0 < x.1 ∧ D.getD x.1 < x.1} :=
    measurable_fst (Set.to_countable {n | 0 < n ∧ D.getD n < n}).measurableSet
  have h₂ : MeasurableSet {x : Case | x.1 = 0} := measurable_fst (measurableSet_singleton 0)
  refine ⟨?_,by linarith [(interval P D).2.2.1]⟩
  rw [target,lowerMean,←integral_sub hi hj,←integral_indicator h₁,←integral_indicator h₂,
    ←integral_add (hi.indicator h₁) (hi.indicator h₂)]
  congr 1
  funext x
  simp only [visibleY,visible,Set.indicator,Set.mem_setOf_eq]
  split_ifs <;> first | omega | ring

theorem eq522 {B : ℝ} (hb : 0 < B) (t : ℕ) (ht : t = 0 ∨ ⌊B/4⌋₊ < t) :
    1/2 ≤ weight B t := by
  rcases ht with rfl|ht
  · norm_num [weight]
  have h := Nat.floor_lt (show (0:ℝ) ≤ B/4 by positivity) |>.mp ht
  linarith [large_weight (by norm_num : (1:ℝ) ≤ 2) hb (by linarith : B ≤ 2^2*(t:ℝ))]

theorem eq523 (F : Measure ℕ) [IsProbabilityMeasure F] (D : Cap) {B : ℝ} (hb : 0 < B) :
    F.real {t | visible D t ∧ horizon D B < t} ≤ 2 * rate B F := by
  rw [horizon,←(voluntary_truncation F D ⌊B/4⌋₊).1]
  exact sub_le_iff_le_add'.mpr (tail_compare F D hb)

theorem eq524 (P : Measure Case) [IsProbabilityMeasure P] (D : Cap) {B : ℝ} (hb : 0 < B) :
    target P - lowerMean (some (horizon D B)) P ≤
      mass D (marginal P) + (marginal P).real {t | visible D t ∧ horizon D B < t} ∧
    mass D (marginal P) + (marginal P).real {t | visible D t ∧ horizon D B < t} ≤
      mass D (marginal P) + 2 * rate B (marginal P) := by
  refine ⟨?_,add_le_add_left (eq523 _ D hb) _⟩
  rw [horizon,←(voluntary_truncation (marginal P) D ⌊B/4⌋₊).1,add_sub_cancel]
  exact (eq521 P _).2

end
end FirstBatch.V
