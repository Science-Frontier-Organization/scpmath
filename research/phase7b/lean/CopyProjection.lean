import OrderedCopy
import Hierarchy

namespace Phase7B.Copy
open Uniform Order Probe

def stretch (d n : Nat) := (n+2)^(d+3)
def tape (d : Nat) {n} (x : Tape n) : Tape (stretch d n) := fun i => bits x (i.val%(n+2))
def pullback (d : Nat) (f : Language) : Language := fun n x => f (stretch d n) (tape d x)

theorem padded (A : Program) (one : Single A) :
    ∃ f, OnePass f ∧ A.language=pullback A.power f := by
  obtain ⟨a,g⟩ := one
  obtain ⟨d,w⟩ := space_poly
  let C := fun n : Nat => (n+2)^(d+2)
  have big (n) : stopBound n ≤ C n := Nat.le_trans (w n)
    (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨B,_,_,_,b⟩ := write_program (fixed A a) d (A.guesses+1)
  have bb (n) (y : Tape n) (t) : Success B y t ↔ Has (R A a C) y 0 t := by
    rw [counted,b]
    exact Iff.rfl
  refine ⟨B.language,⟨B,rfl,?_⟩,?_⟩
  · rintro n x ⟨t,z⟩
    exact ⟨t,z,every ((bb n x t).mp z)⟩
  · funext n x
    apply propext
    have e : B.language (size A n) (replicate A x) ↔ A.language n x := by
      rw [Success.language]
      simp only [bb]
      exact projected big g x
    unfold replicate at e
    rw [power] at e
    exact e.symm

theorem representation {f : Language} (h : NL f) :
    ∃ d g, OnePass g ∧ f=pullback d g := by
  obtain ⟨A,rfl⟩ := h
  obtain ⟨P,one,_,e⟩ := single_probe A
  have z : A.language=P.language := by
    funext n x
    simp only [Success.language,e]
  obtain ⟨g,v,w⟩ := padded P one
  exact ⟨_,_,v,z.trans w⟩

theorem failure_of_closure (k : Nat → Nat) (h : ∃ N, ∀ n, N≤n → k n≤quota n) :
    ∃ d g, OnePass g ∧ Limited k g ∧ pullback d g=hard ∧ ¬ Limited k (pullback d g) := by
  obtain ⟨d,g,a,e⟩ := representation (subset_L Verifier.in_L)
  have h₁ := limited_mono (fun _ => 0) k (fun n => Nat.zero_le _) _ (below_RO _ a)
  exact ⟨d,g,a,h₁,e.symm,by rw [← e]; exact lower k h⟩

#print axioms representation
#print axioms failure_of_closure
end Phase7B.Copy
