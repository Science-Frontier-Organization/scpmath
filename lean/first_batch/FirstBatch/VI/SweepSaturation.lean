import FirstBatch.VI.SweepHierarchy

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


open Network
noncomputable section

abbrev BudgetClass := (ℕ → ℕ) → ClassOf

def union (C : BudgetClass) (h : ℕ → ℕ) : ClassOf := fun f =>
  ∃ c : ℝ, 0 < c ∧ C (rate h c) f

/-- All three statements of Theorem 5.2, with classes of fixed tables
and the original condition on the upper and lower limits. -/
def Saturation (C : BudgetClass) (h : ℕ → ℕ) (a b : ℝ) (K : ℕ → ℕ) : Prop :=
  let A := C (rate h a)
  let B := C (rate h b)
  (A = B ↔ A = union C h) ∧
  (Meet TapeL A = Meet TapeL B ↔ Phase7B.Sub (Meet TapeL (union C h)) A) ∧
  ∀ f, union C h f → ¬ A f → ∃ j, B (iter K f j) ∧ ¬ A (iter K f j) ∧
    (TapeL f → TapeL (iter K f j)) ∧
    ((∀ n, K n ≤ n) → TapeAC f → TapeAC (iter K f j))

theorem theorem52 {h a b K U} (p : Admissible h a b K U) :
    Saturation TapeMachine.Class h a b K ∧ Saturation TapeD h a b K := by
  rw [show TapeMachine.Class = Limited from funext tape_class,
      show TapeD = D from funext tape_D]
  simp only [Saturation,tape_L,tape_AC]
  have hb := p.left.trans_lt p.gap
  obtain ⟨a₁,a₂⟩ := VI.theorem52 p.toPair p.left p.gap
  obtain ⟨b₁,b₂⟩ := D.theorem52 p.toPair p.left p.gap
  refine ⟨⟨a₁,a₂,fun _ w l => theorem52_three p.toPair hb w l⟩,⟨b₁,b₂,?_⟩⟩
  intro f w l
  obtain ⟨j,z,e,_,g,_⟩ := D.saturation_witness p.toPair hb w l
  exact ⟨j,z,e,fun _ => g,fun le a => iterate_uniform p.fst le a j⟩

#print axioms theorem52
end
end FirstBatch.VI.Sweep
