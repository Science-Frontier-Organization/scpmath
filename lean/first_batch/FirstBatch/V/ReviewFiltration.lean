import FirstBatch.V.Truncation
import Mathlib.Probability.Process.Stopping

/-! # §7.3 with the natural cost filtration -/

namespace FirstBatch.V
open MeasureTheory Finset
noncomputable section

variable {α : Type*} [MeasurableSpace α] {X : α → ℝ}

def costRecord (X : α → ℝ) (n : ℕ) (w : ℕ → α) (i : ℕ) :=
  if i < n then X (w i) else 0

theorem measurable_costRecord (mx : Measurable X) (n : ℕ) :
    Measurable (costRecord X n) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i < n
  · simp only [costRecord,if_pos hi]
    exact mx.comp (measurable_pi_apply i)
  · simp only [costRecord,if_neg hi]
    exact measurable_const

/-- At time n the exact first n costs are observed. Padding by zero
puts all finite prefixes in one common trajectory space. -/
def costFiltration (mx : Measurable X) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := MeasurableSpace.comap (costRecord X n) inferInstance
  mono' := by
    intro n k h E he
    obtain ⟨A,ha,rfl⟩ := he
    refine ⟨_,(measurable_costRecord (X := id) measurable_id n) ha,?_⟩
    have e : costRecord id n ∘ costRecord X k = costRecord X n := by
      funext w i
      simp only [Function.comp_apply,costRecord,id]
      split_ifs <;> first | rfl | omega
    rw [←Set.preimage_comp,e]
  le' := by
    intro n E he
    obtain ⟨A,ha,rfl⟩ := he
    exact measurable_costRecord mx n ha

theorem overflow_isStoppingTime {h b : ℝ} (c : Cost X h) (hb : 0 ≤ b) :
    IsStoppingTime (costFiltration c.meas) (fun w => done X b w + 1) := by
  intro n
  refine ⟨{z : ℕ → ℝ | b < spent id n z},
    measurableSet_lt measurable_const (meas_spent measurable_id n),?_⟩
  ext w
  have e : spent id n (costRecord X n w) = spent X n w := by
    apply sum_congr rfl
    intro i hi
    simp [costRecord,mem_range.mp hi]
  rw [Set.mem_preimage,Set.mem_setOf,Set.mem_setOf,e,Nat.succ_le_iff,←not_le,
    ←c.done_ge w hb]
  omega

theorem stopping_prefix (mx : Measurable X) {N : (ℕ → α) → ℕ}
    (h : IsStoppingTime (costFiltration mx) N) : Stopping X N := by
  intro n w v h₁
  obtain ⟨A,_,he⟩ := h n
  have e : costRecord X n w = costRecord X n v := by
    funext i
    simp only [costRecord]
    split_ifs with hi
    · exact h₁ i hi
    · rfl
  change w ∈ {u | N u ≤ n} ↔ v ∈ {u | N u ≤ n}
  rw [←he,Set.mem_preimage,Set.mem_preimage,e]

theorem completed_not_isStoppingTime :
    ¬ IsStoppingTime (costFiltration (measurable_of_countable exampleCost)) (done exampleCost 7) :=
  fun h => not_stopping (stopping_prefix _ h)

end
end FirstBatch.V
