import FirstBatch.VI.DetOneTapeStep

/-! # A fixed-table one-way machine compiled to a Reader -/
namespace FirstBatch.VI.OneTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine

namespace Machine
variable {A : Machine} {R : Reader} {n i q v : ℕ} {s u : A.State n}
  {x : Tape n} {t w : List (Fin n)} {b : Bool} {r : Row A.controls}

lemma reader_live (p : R.Run x i q t) : q ≠ 2 := by
  cases p with
  | done => decide
  | go _ _ l => exact l.2

namespace Compiled

lemma extend (c : Compiled A R) (h : A.enabled n s (bits x s.1.val) u)
    (p : R.Run x u.1.val (A.work.code n u.2) t) :
    R.Run x s.1.val (A.work.code n s.2) (ask n s.1.val ++ t) := by
  obtain ⟨l,v,hv,d,e⟩ := c.push h
  apply Reader.Run.go (v:=v) (by omega) (Nat.lt_of_lt_of_le (A.work.code_fit ..) (c.room n)) l hv
  rw [d,e]
  exact p

theorem forward (c : Compiled A R) (p : (A.system n).Run x s t) :
    ∃ w, R.Run x s.1.val (A.work.code n s.2) w ∧ t.Sublist w := by
  induction p with
  | @done s h =>
    rw [(A.work.code_one ..).mpr h]
    exact ⟨[],.done,.refl _⟩
  | silent e _ ih =>
    obtain ⟨w,p,h⟩ := ih
    exact ⟨_,c.extend (internal e) p,h.trans (List.sublist_append_right ..)⟩
  | @probe s u t j e _ ih =>
    obtain ⟨w,p,h⟩ := ih
    obtain ⟨a,b⟩ := query e
    exact ⟨_,c.extend a p,by rw [b];exact List.Sublist.cons₂ j h⟩

theorem backward (c : Compiled A R) (p : R.Run x i q t)
    (s : A.State n) (ei : i = s.1.val) (eq : q = A.work.code n s.2) :
    ∃ w, (A.system n).Run x s w ∧ w.Sublist t := by
  induction p generalizing s with
  | done =>
    exact ⟨[],.done ((A.work.code_one ..).mp eq.symm),.refl _⟩
  | @go i q v t _ _ l _ p ih =>
    subst i q
    obtain ⟨u,a,d,e⟩ := c.pull l (reader_live p)
    obtain ⟨w,g,h⟩ := ih u e d
    obtain ⟨z,r,j⟩ := attach a g
    exact ⟨z,r,j.trans (h.append_left _)⟩

theorem source (c : Compiled A R) (p : (A.system n).Run x (A.init n) t) :
    ∃ w, R.Run x 0 0 w ∧ t.Sublist w := by
  obtain ⟨w,h,e⟩ := c.forward p
  refine ⟨ask n 0 ++ w,?_,e.trans (List.sublist_append_right ..)⟩
  apply Reader.Run.go (v:=0) (Nat.zero_le _) (Nat.lt_trans (by decide) (R.shell.room _))
    init_live (Nat.pow_pos (Nat.succ_pos _))
  obtain ⟨a,b⟩ := c.initial n 0 (bits x 0)
  rw [a,b]
  exact h

theorem recover (c : Compiled A R) (p : R.Run x 0 0 w) :
    ∃ t, (A.system n).Run x (A.init n) t ∧ t.Sublist w := by
  cases p with
  | @go _ _ v t _ _ _ _ p =>
    obtain ⟨a,b⟩ := c.initial n v (bits x 0)
    obtain ⟨u,g,l⟩ := c.backward p (A.init n) b a
    exact ⟨u,g,l.trans (List.sublist_append_right ..)⟩

theorem language (c : Compiled A R) : R.language = A.family.language := by
  funext n x
  apply propext
  constructor
  · rintro ⟨w,p⟩
    obtain ⟨t,h,_⟩ := c.recover p
    exact ⟨t,h⟩
  · rintro ⟨t,p⟩
    obtain ⟨w,h,_⟩ := c.source p
    exact ⟨w,h⟩

end Compiled

theorem compile (A : Machine) : ∃ R : Reader, R.language = A.family.language ∧
    (∀ {n} (x : Tape n) t, (A.system n).Run x (A.init n) t →
      ∃ w, R.Run x 0 0 w ∧ t.Sublist w) ∧
    (∀ {n} (x : Tape n) w, R.Run x 0 0 w →
      ∃ t, (A.system n).Run x (A.init n) t ∧ t.Sublist w) := by
  obtain ⟨R,c⟩ := A.realize
  exact ⟨R,c.language,fun _ _ => c.source,fun _ _ => c.recover⟩

end Machine
end FirstBatch.VI.OneTape
