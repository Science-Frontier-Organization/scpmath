import FirstBatch.VI.SweepPhysical
import FirstBatch.VI.DetList

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


/-! §§4.1–4.2. These statements use the transition tables at every length. -/

theorem corollary44 {k u : ℕ → ℕ} (e : ∃ N, ∀ n, N ≤ n → k n ≤ u n) :
    Phase7B.Sub (TapeMachine.Class k) (TapeMachine.Class u) ∧
    Phase7B.Sub (TapeD k) (TapeD u) := by
  rw [tape_class,tape_class,tape_D,tape_D]
  exact ⟨Uniform.eventually_mono e,D.eventually_mono e⟩

theorem lemma46 (K U : ℕ → ℕ) (f : Language) :
    ((∀ n, K n ≤ n) → changed K (changed K f) = changed (fun n => K (K n)) f) ∧
    ∀ n, n ≤ U n → K (U n) = n → ∀ x, (changed U (changed K f) n x ↔ f n x) :=
  ⟨fun h => windows h f,fun _ le h x => double_eq U K f x h le⟩

/-- The actual finite patch has zero reread support on short inputs.
Every original accepting trace is retained verbatim on all other lengths. -/
theorem finite_patch (A : Machine) (N : ℕ) (g : Language) :
    ∃ B : Machine, (Deterministic A → Deterministic B) ∧
      (∀ n, n < N → ∀ (x : Tape n) t, Accepted B x t ↔ g n x ∧ t = List.finRange n) ∧
      ∀ n, N ≤ n → ∀ (x : Tape n) t, Accepted B x t ↔ Accepted A x t := by
  obtain ⟨P,d,v⟩ := represent A
  obtain ⟨Q,_,z,small,big⟩ := patch_once P N g
  obtain ⟨B,det,_,h⟩ := reverse_compiler Q
  exact ⟨B,fun a => det (z.trans (d a)),fun n l x t => (h n x t).trans (small x t l),
    fun n l x t => (h n x t).trans ((big x t l).trans (v n x t).symm)⟩

theorem lemma47 {f g : Language} (e : TailEq f g) (k : ℕ → ℕ) :
    (TapeMachine.Class k f ↔ TapeMachine.Class k g) ∧
    (TapeL f ↔ TapeL g) ∧ (TapeD k f ↔ TapeD k g) := by
  rw [tape_class,tape_L,tape_D]
  exact ⟨(VI.lemma47 e k).1,(VI.lemma47 e k).2,D.lemma47 e⟩

#print axioms finite_patch
#print axioms lemma46
#print axioms lemma47
#print axioms corollary44
end FirstBatch.VI.Sweep
