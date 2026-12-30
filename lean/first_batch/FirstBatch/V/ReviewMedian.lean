import FirstBatch.V.AuditRenewal
import FirstBatch.V.AppendixA
import FirstBatch.V.Median

/-! # §7.3. An explicit example of median bias -/

namespace FirstBatch.V
open MeasureTheory Finset Audit
open scoped Classical unitInterval
noncomputable section
variable {α : Type*}

def vote (E : Set α) (x : α) : ℝ := if x ∈ E then 1 else 0
def majorityThree (E : Set α) (w : ℕ → α) := median 1 (fun i => vote E (w i))

theorem majority_pair (E : Set α) (w : ℕ → α) {i j : ℕ}
    (hi : i < 3) (hj : j < 3) (ne : i ≠ j) (e : vote E (w i) = vote E (w j)) :
    majorityThree E w = vote E (w i) := by
  have h : vote E (w i) ≤ 1 := by unfold vote; split_ifs <;> norm_num
  have a : ({i,j} : Finset ℕ) ⊆ range (2*1+1) := by
    intro k hk
    simp at hk
    exact mem_range.mpr (by omega)
  have b : 1 < ({i,j} : Finset ℕ).card := by simp [ne]
  have g := middle (f := fun k => vote E (w k)) (U := vote E (w i)) a b h
    (fun k hk => by
      simp at hk
      rcases hk with rfl|rfl <;> simp [e])
  exact le_antisymm g.2 g.1

theorem majority_three_formula (E : Set α) (w : ℕ → α) :
    majorityThree E w =
      if w 0 ∈ E then (if w 1 ∈ E then 1 else vote E (w 2))
      else (if w 1 ∈ E then vote E (w 2) else 0) := by
  have h₀₁ := majority_pair E w (by decide : 0 < 3) (by decide : 1 < 3) (by decide)
  have h₂₀ := majority_pair E w (by decide : 2 < 3) (by decide : 0 < 3) (by decide)
  have h₂₁ := majority_pair E w (by decide : 2 < 3) (by decide : 1 < 3) (by decide)
  by_cases h₀ : w 0 ∈ E <;> by_cases h₁ : w 1 ∈ E <;> by_cases h₂ : w 2 ∈ E <;>
    simp [vote,h₀,h₁,h₂] at h₀₁ h₂₀ h₂₁ ⊢ <;> assumption

theorem mean_three [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {E : Set α} (he : MeasurableSet E) :
    (∫ w, majorityThree E w ∂iid μ) = 3*(μ.real E)^2 - 2*(μ.real E)^3 := by
  have m : Measurable (vote E) := Measurable.ite he measurable_const measurable_const
  have m₃ : Measurable (majorityThree E) :=
    meas_median 1 (fun i => m.comp (measurable_pi_apply i))
  have h₃ : Test (majorityThree E) := by
    refine ⟨m₃,1,fun w => ?_⟩
    have h := median_range 1 (fun i => vote E (w i))
      (fun i => by dsimp only [vote]; split_ifs <;> norm_num)
    rw [majorityThree,abs_of_nonneg h.1]
    exact h.2
  have ev : (∫ w, vote E (w 0) ∂iid μ) = μ.real E := by
    rw [coord_mean μ m 0]
    unfold vote
    rw [two_valued μ he]
    ring
  let p := μ.real E
  have ex (x : α) : (∫ w, majorityThree E (prepend x w) ∂iid μ) =
      if x ∈ E then p*1 + (1-p)*p else p*p + (1-p)*0 := by
    have mp : Measurable (prepend x) :=
      meas_prepend.comp (measurable_const.prodMk measurable_id)
    have t := h₃.comp mp
    rw [peel μ t.meas (t.int (iid μ))]
    have ey (y : α) : (∫ w, majorityThree E (prepend x (prepend y w)) ∂iid μ) =
        if x ∈ E then (if y ∈ E then 1 else p) else (if y ∈ E then p else 0) := by
      simp only [majority_three_formula,prepend]
      split_ifs <;> simp [ev,p]
    simp only [ey]
    split_ifs <;> rw [two_valued μ he]
  rw [peel μ m₃ (h₃.int (iid μ))]
  simp only [ex]
  rw [two_valued μ he]
  unfold p
  ring

/-- Each of the three i.i.d. estimates is individually unbiased for 1/4. -/
theorem median_bias :
    let E := {u : I | (u:ℝ) ≤ 1/4}
    (∫ u, vote E u) = 1/4 ∧ (∫ w, majorityThree E w ∂iid volume) = 5/32 ∧
    (∫ w, majorityThree E w ∂iid volume) ≠ ∫ u, vote E u := by
  intro E
  have he : MeasurableSet E := measurableSet_le measurable_subtype_coe measurable_const
  have p : volume.real E = 1/4 := coin _ (by norm_num) (by norm_num)
  have e : (∫ u, vote E u) = 1/4 := by
    unfold vote
    rw [two_valued volume he,p]
    ring
  rw [e,mean_three volume he,p]
  norm_num

end
end FirstBatch.V
