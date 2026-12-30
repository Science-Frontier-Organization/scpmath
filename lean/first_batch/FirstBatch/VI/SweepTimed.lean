import FirstBatch.VI.SweepClockTable
import FirstBatch.VI.SweepPhysical
import FirstBatch.VI.TimerCompile

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


/-! A physical totalizer for Remark 3.3. Its clock uses a private work
register and cannot affect the address register. Every accepted trace
of the timed machine already occurs in the original. The reverse map
may delete cycles and hence yield a sublist. -/
open Counter

theorem timed_program (P : Program) :
    ∃ B : Machine, AllHalt B ∧ (P.guesses = 0 → Deterministic B) ∧
      ∀ n (x : Tape n) t,
        (Accepted B x t → Success P x t) ∧
        (Success P x t → ∃ u, Accepted B x u ∧ u.Sublist t ∧ cost u ≤ cost t) := by
  obtain ⟨c,z,d,hz,hz',det,v⟩ := compile_timed P
  let B := build z (timed z c) d
  refine ⟨B,build_halts hz le_rfl hz'.le d,fun h => build_det ?_,?_⟩
  · rw [timed_det]
    exact det h
  intro n x t
  have eq (u) : Accepted B x u ↔ Accept (timed z c) (2^(span d n)) x u :=
    build_iff (timed_width hz) hz'.le d x u
  obtain ⟨a,b⟩ := v x t _ (space d n)
  refine ⟨fun w => a ((eq t).mp w),fun w => ?_⟩
  obtain ⟨u,f,l,e⟩ := b w
  exact ⟨u,(eq u).mpr f,l,e⟩

theorem totalize (A : Machine) :
    ∃ B : Machine, AllHalt B ∧ (Deterministic A → Deterministic B) ∧
      B.family.language = A.family.language ∧
      (∀ k, B.family.Limited k ↔ A.family.Limited k) ∧
      (∀ n (x : Tape n) t, Accepted B x t → Accepted A x t) ∧
      (∀ n (x : Tape n) t, Accepted A x t →
        ∃ u, Accepted B x u ∧ u.Sublist t ∧ cost u ≤ cost t) := by
  obtain ⟨P,d,w⟩ := represent A
  obtain ⟨B,h,g,c⟩ := timed_program P
  have first (n) (x : Tape n) (t) (r : Accepted B x t) : Accepted A x t :=
    (w n x t).mpr ((c n x t).1 r)
  have second (n) (x : Tape n) (t) (r : Accepted A x t) :=
    (c n x t).2 ((w n x t).mp r)
  have eq : B.family.language = A.family.language := by
    funext n x
    apply propext
    constructor
    · rintro ⟨t,u⟩
      exact ⟨t,first _ _ _ u⟩
    · rintro ⟨t,u⟩
      obtain ⟨v,b,_⟩ := second _ _ _ u
      exact ⟨v,b⟩
  refine ⟨B,h,fun a => g (d a),eq,fun k => ?_,first,second⟩
  constructor
  · intro b n x a
    obtain ⟨t,r,e⟩ := b n x (show B.family.language n x from eq.symm ▸ (show A.family.language n x from a))
    exact ⟨t,first _ _ _ r,e⟩
  · intro b n x a
    obtain ⟨t,r,e⟩ := b n x (show A.family.language n x from eq ▸ (show B.family.language n x from a))
    obtain ⟨v,u,_,j⟩ := second _ _ _ r
    exact ⟨v,u,j.trans e⟩

theorem halting_class {k f} :
    TapeMachine.Class k f ↔
      ∃ A : Machine, AllHalt A ∧ A.family.language = f ∧ A.family.Limited k := by
  constructor
  · rintro ⟨A,rfl,b⟩
    obtain ⟨B,h,_,e,v,_⟩ := totalize A
    exact ⟨B,h,e,(v _).mpr b⟩
  · exact fun ⟨A,_,eq,b⟩ => ⟨A,eq,b⟩

theorem halting_det {k f} :
    TapeD k f ↔
      ∃ A : Machine, AllHalt A ∧ Deterministic A ∧ A.family.Limited k ∧ A.family.language = f := by
  constructor
  · rintro ⟨A,d,b,rfl⟩
    obtain ⟨B,h,g,e,v,_⟩ := totalize A
    exact ⟨B,h,g d,(v _).mpr b,e⟩
  · exact fun ⟨A,_,d,b,e⟩ => ⟨A,d,b,e⟩

#print axioms totalize
#print axioms halting_class
#print axioms halting_det
end FirstBatch.VI.Sweep
