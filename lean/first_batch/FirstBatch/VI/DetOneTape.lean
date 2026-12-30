import FirstBatch.VI.DetOneTapeReader
import FirstBatch.VI.SweepTransducer
import PullL

/-!
# VI §7 for actual finite transition tables

The source has a separate, possibly stationary, one-way input head.
The target is the random-access work/address-track machine of the
archive. All accepting traces of the buffered target are increasing.
-/
namespace FirstBatch.VI.OneTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase7B.Order

def TapeOrder : ClassOf := fun f => ∃ A : TapeMachine.Machine, A.family.language = f ∧
  ∀ n (x : Tape n), A.family.language n x →
    ∃ t, (A.system n).Run x (A.start n) t ∧ Increasing t

def TapeNL : ClassOf := fun f => ∃ A : TapeMachine.Machine, A.family.language = f

theorem ordered_eq : TapeOrder = OnePass := by
  funext f
  apply propext
  constructor
  · rintro ⟨A,rfl,o⟩
    obtain ⟨P,_,e,h⟩ := A.simulate
    refine ⟨P,e,?_⟩
    intro n x p
    obtain ⟨t,a,b⟩ := o n x (e ▸ p)
    exact ⟨t,(h n x t).mp a,b⟩
  · rintro ⟨P,rfl,o⟩
    obtain ⟨A,_,e,h⟩ := Sweep.reverse_compiler P
    refine ⟨A,e,?_⟩
    intro n x p
    obtain ⟨t,a,b⟩ := o n x (e ▸ p)
    exact ⟨t,(h n x t).mpr a,b⟩

theorem ordered_table (A : Machine) :
    ∃ B : TapeMachine.Machine, B.family.language = A.family.language ∧
      ∀ {n} (x : Tape n) t, (B.system n).Run x (B.start n) t → Increasing t := by
  obtain ⟨R,e,_⟩ := A.compile
  obtain ⟨P,_,h⟩ := R.compile
  obtain ⟨C,_,_,g⟩ := Buffer.buffer P
  obtain ⟨B,_,c,b⟩ := Sweep.reverse_compiler C
  refine ⟨B,?_,?_⟩
  · rw [c,←e]
    funext n x
    apply propext
    rw [Success.language,Reader.language]
    constructor
    · rintro ⟨t,p⟩
      obtain ⟨w,a,_⟩ := (g x t).mp p
      exact ⟨w,(h x w).mp a⟩
    · rintro ⟨w,p⟩
      exact ⟨_,(g x _).mpr ⟨w,(h x w).mpr p,rfl⟩⟩
  · intro n x t a
    obtain ⟨w,p,rfl⟩ := (g x t).mp ((b n x t).mp a)
    exact Buffer.trim_increasing ((h x w).mp p).ordered.1 _

theorem inclusion : Phase7B.Sub OneNL TapeOrder := by
  rintro f ⟨A,rfl⟩
  obtain ⟨B,e,h⟩ := ordered_table A
  refine ⟨B,e,?_⟩
  rintro n x ⟨t,a⟩
  exact ⟨t,a,h x t a⟩

theorem theorem72 :
    Phase7B.Sub OneNL TapeOrder ∧
    Phase7B.Proper TapeOrder (TapeMachine.Class (fun _ => 0)) ∧
    Sweep.TapeL halves ∧ TapeMachine.Class (fun _ => 0) halves ∧ ¬ TapeOrder halves := by
  refine ⟨inclusion,?_⟩
  rw [ordered_eq,Sweep.tape_class,Sweep.tape_L]
  exact ⟨Order.proper,in_RO.1,in_RO.2,no_pass⟩

theorem theorem73 {f : Language} (h : TapeNL f) :
    ∃ d g, TapeOrder g ∧ f = Copy.pullback d g := by
  rw [ordered_eq]
  apply Copy.representation
  rw [←Sweep.tape_NL]
  exact h

theorem corollary74 (k : ℕ → ℕ) (h : ∃ N, ∀ n, N ≤ n → k n ≤ quota n) :
    ∃ d g, TapeOrder g ∧ TapeMachine.Class k g ∧ Copy.pullback d g = hard ∧
      ¬ TapeMachine.Class k (Copy.pullback d g) := by
  rw [ordered_eq,Sweep.tape_class]
  exact Copy.failure_of_closure k h

theorem inverse_L (d : ℕ) {f : Language} (h : Sweep.TapeL f) :
    Sweep.TapeL (Copy.pullback d f) := by
  rw [Sweep.tape_L] at h ⊢
  exact Copy.inverse_L d h

theorem corollary75 (k : ℕ → ℕ) :
    Phase7B.Sub (TapeMachine.Class k) Sweep.TapeL ↔ Sweep.TapeL = TapeNL := by
  unfold TapeNL
  rw [Sweep.tape_class,Sweep.tape_L,Sweep.tape_NL]
  exact Copy.limited_vs_L k

#print axioms theorem72
#print axioms corollary75
end FirstBatch.VI.OneTape
