import FirstBatch.VI.SweepPatching
import FirstBatch.VI.SweepSaturation

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


open Phase7B.Rates
noncomputable section

abbrev TapeNL : ClassOf := fun f => ∃ A : Machine, A.family.language = f

/-- Linear-scale saturation in both models. -/
theorem corollary53 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    let A := TapeMachine.Class (rate id a)
    let B := TapeMachine.Class (rate id b)
    (A = B ↔ A = TapeNL) ∧
    (Meet TapeL A = Meet TapeL B ↔ Phase7B.Sub TapeL A) ∧
    (TapeD (rate id a) = TapeD (rate id b) ↔ TapeD (rate id a) = TapeL) := by
  simp only [show TapeNL = NL from tape_NL,tape_L,tape_class,tape_D]
  exact ⟨(VI.corollary53 ha hab).1,(VI.corollary53 ha hab).2,D.corollary53 ha hab⟩

theorem exact_rate (a d : ℕ) :
    rate id ((a:ℝ)/d) = budget a d := by
  funext n
  rw [rate,id,div_mul_eq_mul_div,mul_comm,←Nat.cast_mul,
    Nat.floor_div_natCast,Nat.floor_natCast]
  rfl

def RationalList (C : BudgetClass) (a b d : ℕ) (f : Language) : Prop :=
  ∃ h, a ≤ h ∧ h < d ∧
    C (rate id ((b:ℝ)/d)) (changed (shrink a h) f) ∧
    ¬ C (rate id ((a:ℝ)/d)) (changed (shrink a h) f) ∧
    (TapeL f → TapeL (changed (shrink a h) f)) ∧
    (TapeAC f → TapeAC (changed (shrink a h) f))

/-- Proposition 5.4, with the circuit condition for arbitrary directly
generated networks and the analogous list in Remark 6.9. -/
theorem proposition54 {a b d : ℕ} (ab : a < b) (bd : b ≤ d) (f : Language) :
    (TapeNL f → ¬TapeMachine.Class (rate id ((a:ℝ)/d)) f →
      RationalList TapeMachine.Class a b d f) ∧
    (TapeL f → ¬TapeD (rate id ((a:ℝ)/d)) f → RationalList TapeD a b d f) := by
  simp only [RationalList,exact_rate,tape_class,tape_D,tape_L,show TapeNL = NL from tape_NL,tape_AC]
  refine ⟨fun h e => Network.proposition54_uniform ab bd h e,?_⟩
  intro h e
  obtain ⟨i,w,v,z,t,l,_⟩ := D.proposition54 ab bd h e
  exact ⟨i,w,v,z,t,fun _ => l, Network.theorem45_three (term_length (shrink_ok a i)) (shrink_le w)⟩

/-- The same explicit padded language works against every sublinear
nondeterministic budget and has a deterministic upper bound. -/
theorem remark63 {c : ℕ} {b : ℝ} (hc : 0 < c) (hb : 1/(c:ℝ) ≤ b) :
    TapeL (pad c) ∧ TapeAC (pad c) ∧ TapeD (rate id b) (pad c) ∧
      TapeMachine.Class (rate id b) (pad c) ∧
      ∀ k, sublinear k → ¬ TapeMachine.Class k (pad c) := by
  simp only [tape_L,tape_AC,tape_D,tape_class]
  obtain ⟨l,a,b,z⟩ := D.explicit_zero hc hb
  exact ⟨l,Network.uniform a,b,D.subset b,fun k h e => z ⟨k,h,e⟩⟩

#print axioms corollary53
#print axioms proposition54
#print axioms remark63
end
end FirstBatch.VI.Sweep
