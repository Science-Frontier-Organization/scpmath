import FirstBatch.VI.TwoWayRead

/-! # Whole-machine simulation by the finite local rule relation. -/
namespace FirstBatch.VI.Textbook.Shuttle
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

variable {A : Machine} {n : ℕ} {x : Tape n}


variable {q u : A.Config n} {t : List (Fin n)}

theorem prepend (g : A.move x q u t)
    (cont : ∀ d, Wins x (base u d .entry)) (d : Bits (A.W n)) :
    Wins x (base q d .entry) := by
  have live := ((valid_move q u).mp ⟨t,g⟩).1
  have f := deliver x q d live
  obtain ⟨k,h⟩ := cont (Sweep.bin _ n)
  have step := (issue (x:=x) q live _).mpr ⟨u,t,g,rfl⟩
  exact f.intro ⟨k+1,.step step h⟩

theorem forward (h : (A.system n).Run x q t) (d : Bits (A.W n)) :
    Wins x (base q d .entry) := by
  induction h generalizing d with
  | done e => exact ⟨0,.done ⟨e,rfl⟩⟩
  | silent e _ ih => exact prepend (Machine.internal_move e) ih d
  | probe e _ ih => exact prepend (Machine.query_move e) ih d

theorem back (k : ℕ) (q : A.Config n) (d : Bits (A.W n))
    (h : (table A).Run x k (base q d .entry)) : ∃ t, (A.system n).Run x q t := by
  by_cases done : A.accepts n q
  · exact ⟨[],.done done⟩
  have f := deliver x q d done
  obtain ⟨j,b,w⟩ := f.elim h
  cases w with
  | done z => cases z.2
  | @step _ y i g z =>
    obtain ⟨u,t,m,rfl⟩ := (issue q done y).mp g
    obtain ⟨s,v⟩ := back i u (Sweep.bin _ n) z
    exact ⟨t++s,Machine.attach m v⟩
termination_by k
decreasing_by omega

theorem same_language (A : Machine) : (table A).language = A.family.language := by
  funext n x
  apply propext
  constructor
  · rintro ⟨k,h⟩
    exact back k (A.start n) (fun _ => false) h
  · rintro ⟨t,h⟩
    exact forward (A:=A) (q:=A.start n) h (fun _ => false)

/-- The same local table works for every length and every binary input.
The finite control stores flags and the pending reply, never a position. -/
theorem simulate (A : Machine) :
    ∃ (Q : Type) (_ : Finite Q) (M : TM Q), M.multiplier = A.multiplier ∧
      (Sweep.Deterministic A → M.Det) ∧ M.language = A.family.language :=
  ⟨Ctrl A,ctrl_finite A,table A,rfl,deterministic,same_language A⟩

#print axioms simulate

end FirstBatch.VI.Textbook.Shuttle
