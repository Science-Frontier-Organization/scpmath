import FirstBatch.VI.SweepNetwork
import FirstBatch.VI.DetHierarchy
import FirstBatch.VI.Transfer

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


open Phase6B.Boolean Phase6B.Ports Phase6B.Semantic Phase6B.Eight
noncomputable section
variable {h K U : ℕ → ℕ} {a b : ℝ} {p q : ℕ}

/-- Exact separation including a witness in both additional classes. -/
def Separates (A B : ClassOf) :=
  Phase7B.Proper A B ∧ ∃ f, TapeL f ∧ TapeAC f ∧ B f ∧ ¬ A f

def Both (k l : ℕ → ℕ) :=
  Separates (TapeMachine.Class k) (TapeMachine.Class l) ∧ Separates (TapeD k) (TapeD l)

theorem separates {A B : ClassOf} (s : Phase7B.Proper A B ∧
    ∃ f, L f ∧ AC f ∧ B f ∧ ¬ A f) : Separates A B := by
  obtain ⟨u,f,l,v,w,z⟩ := s
  rw [Separates,tape_L,tape_AC]
  exact ⟨u,f,l,Network.uniform v,w,z⟩

theorem both {k l : ℕ → ℕ}
    (u : Phase7B.Proper (Limited k) (Limited l) ∧
      ∃ f, L f ∧ AC f ∧ Limited l f ∧ ¬ Limited k f)
    (v : Phase7B.Proper (D k) (D l) ∧ ∃ f, L f ∧ AC f ∧ D l f ∧ ¬ D k f) : Both k l := by
  rw [Both,tape_class,tape_class,tape_D,tape_D]
  exact ⟨separates u,separates v⟩

theorem theorem61 : TapeL hard ∧ TapeAC hard ∧
    ∀ n, den ≤ n → ∀ (Q : Type) [Finite Q] (G : Graph (Fin n) Q), Reliable G (hard n) →
      (∀ x, hard n x → Cheap G (quota n) x) → 2^(n/step) < Nat.card Q + quota n := by
  rw [tape_L,tape_AC]
  exact ⟨VI.theorem61.1,Network.uniform (of_uniform VI.theorem61.2.1),VI.theorem61.2.2⟩

theorem theorem62 (ha : 0 ≤ a) (ab : a < b) (e : a ≤ 1/(den:ℝ)) :
    Both (rate id a) (rate id b) :=
  both (VI.theorem62 ha ab e) (D.theorem62 ha ab e)

theorem remark64 (ha : 0 ≤ a) (ab : a < b) (e : a ≤ 1/((7*step:ℕ):ℝ)) :
    Both (rate id a) (rate id b) :=
  both (theorem62_wide ha ab e) (D.theorem62_wide ha ab e)

theorem theorem65 (v : TapeMap h) (g : Grows h) (r : Admissible h a b K U) :
    Both (rate h a) (rate h b) :=
  both (VI.theorem65 v.logMap g r.left r.gap r.toPair)
    (D.theorem65 v.logMap g r.left r.gap r.toPair)

theorem corollary67 (hp : 0<p) (pq : p<q) (ha : 0 ≤ a) (ab : a < b) :
    Both (outerRate ((p:ℝ)/q) a) (outerRate ((p:ℝ)/q) b) :=
  both (VI.corollary67 hp pq ha ab) (D.corollary67 hp pq ha ab)

theorem sqrt_example :
    Both (fun n => ⌊Real.sqrt n⌋₊) (fun n => ⌊1.01 * Real.sqrt n⌋₊) := by
  have e := corollary67 (by decide : 0 < 1) (by decide : 1 < 2) (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (1:ℝ) < 1.01)
  unfold outerRate at e
  simpa only [Real.sqrt_eq_rpow,Nat.cast_one,Nat.cast_ofNat,one_mul] using e

theorem corollary68 (hp : 2 ≤ p) (ha : 0 ≤ a) (ab : a < b) :
    Both (rate (polylog p) a) (rate (polylog p) b) :=
  both (VI.corollary68 hp ha ab) (D.corollary68 hp ha ab)

#print axioms theorem61
#print axioms remark64
#print axioms theorem65
#print axioms corollary67
#print axioms sqrt_example
#print axioms corollary68
end
end FirstBatch.VI.Sweep
