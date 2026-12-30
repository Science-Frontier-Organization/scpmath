import FirstBatch.VI.SweepPhysical
import FirstBatch.VI.Candidates

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


open Network
noncomputable section

/-- Binary output on the address track, with no probe rule. Each fixed
query kind has its own table. The query contains all numerical parameters. -/
structure Generator (C : ℕ → Net) : Prop where
  inputs : TapeMap (fun n => (C n).inputs)
  slots : TapeMap (fun n => (C n).slots)
  direct : ∀ q, ∃ Q, TapeMap Q ∧
    ∀ n k p i, Q (Keys.key n k p i) = (C n).get q k p i
  fit : ∀ n, (C n).inputs ≤ n

def TapeAC (f : Language) :=
  ∃ d C, Generator C ∧ ∀ n x, (C n).eval x d 0 0 = true ↔ f n x

theorem generator_iff {C} : Generator C ↔ Network.Generated C := by
  constructor
  · rintro ⟨a,b,q,h⟩
    refine ⟨a.logMap,b.logMap,fun i => ?_,h⟩
    obtain ⟨Q,u,e⟩ := q i
    exact ⟨Q,u.logMap,e⟩
  · rintro ⟨a,b,q,h⟩
    refine ⟨length_iff.mp a,length_iff.mp b,fun i => ?_,h⟩
    obtain ⟨Q,u,e⟩ := q i
    exact ⟨Q,length_iff.mp u,e⟩

theorem tape_AC : TapeAC = Network.UniformAC := by
  funext f
  simp only [TapeAC,Network.UniformAC,generator_iff]

/-- All three parts of the virtual-length theorem in a single machine
model, with the sharper three-way upper bound of part (1). -/
theorem theorem45 {K} (h : TapeMap K) (k : ℕ → ℕ) (f : Language) :
    (TapeMachine.Class k f →
      TapeMachine.Class (fun n => min (k (K n)) (min (K n) n)) (changed K f)) ∧
    (TapeL f → TapeL (changed K f)) ∧
    ((∀ n, K n ≤ n) → TapeAC f → TapeAC (changed K f)) := by
  rw [tape_class,tape_class,tape_L,tape_AC]
  exact ⟨sharp_budget h.logMap,log_L h.logMap,theorem45_three h.logMap⟩

/-- Determinism in the budgeted machine itself, with the same bound. -/
theorem theorem45_det {K f k} (h : TapeMap K) (v : TapeD k f) :
    TapeD (fun n => min (k (K n)) (min (K n) n)) (changed K f) := by
  obtain ⟨A,d,b,rfl⟩ := v
  obtain ⟨B,det,e,g⟩ := sharp_simulation h A
  exact ⟨B,det d,g _ b,e⟩

#print axioms tape_AC
#print axioms theorem45
end
end FirstBatch.VI.Sweep
