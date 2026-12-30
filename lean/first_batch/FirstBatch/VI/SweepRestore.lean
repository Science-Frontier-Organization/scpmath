import FirstBatch.VI.SweepConstruct

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {J L i n : ℕ}
variable {r : R} {a : ℕ} {x : Tape n} {h : 0 < L} {q : State (Aux J) ((J+1)*L)} {t : List (Fin n)}

theorem restores (c : Code) (room : width c ≤ J) : Restores J h x c := by
  induction c with
  | skip =>
    intro r q t _
    rw [lower]
    intro v
    obtain ⟨rfl,rfl⟩ := (exact_iff (idles x _) rfl).mp v
    exact ⟨_,.skip _,rfl⟩
  | inc i =>
    intro r q t fit v
    obtain ⟨z,rfl,rfl⟩ := (inc_iff room (fit _) _).mp v
    exact ⟨_,.inc _ _ z,rfl⟩
  | dec i =>
    intro r q t fit v
    obtain ⟨rfl,rfl⟩ := (exact_iff (dec_run room h x 0 false (fit i)) rfl).mp v
    exact ⟨_,.dec ..,rfl⟩
  | query i =>
    intro r q t fit v
    obtain ⟨rfl,rfl⟩ := (exact_iff (read_run room h x false (fit i)) rfl).mp v
    exact ⟨_,.query ..,rfl⟩
  | seq a b ih jh =>
    intro r q t fit v
    obtain ⟨_,_,_,m,g,rfl⟩ := seq_iff.mp v
    obtain ⟨s,w,rfl⟩ := ih (max_le_iff.mp room).1 fit m
    obtain ⟨u,y,rfl⟩ := jh (max_le_iff.mp room).2 (fit_after h w fit) g
    exact ⟨u,.seq w y,rfl⟩
  | cond i a b ih jh =>
    intro r q t fit v
    rw [width,max_le_iff,max_le_iff] at room
    rw [lower,branch_iff room.1 fit] at v
    split at v
    next z =>
      obtain ⟨_,w,rfl⟩ := ih room.2.1 fit v
      exact ⟨_,.zero z w,rfl⟩
    next z =>
      obtain ⟨_,w,rfl⟩ := jh room.2.2 fit v
      exact ⟨_,.pos z w,rfl⟩
  | loop i a ih =>
    exact restore_loop (max_le_iff.mp room).1 (ih (max_le_iff.mp room).2)
  | pick a b ih jh =>
    intro r q t fit v
    rw [lower] at v
    cases v with
    | left m =>
      obtain ⟨_,w,rfl⟩ := ih (max_le_iff.mp room).1 fit m
      exact ⟨_,.left w,rfl⟩
    | right m =>
      obtain ⟨_,w,rfl⟩ := jh (max_le_iff.mp room).2 fit m
      exact ⟨_,.right w,rfl⟩

def exitCode (J : ℕ) : Cmd (Aux J) := branch J 1 .fail idle
def program (J : ℕ) (c : Code) : Cmd (Aux J) := beginCode J ⨾ lower J c ⨾ exitCode J

theorem program_det (J : ℕ) (c : Code) (d : c.det = true) :
    (program J c).det = true := by
  change (true && ((lower J c).det && true)) = true
  rw [det_lower,d]; rfl

theorem exit_iff (hj : 1 ≤ J) (fit : Fits L r) :
    Run x (exitCode J) (base J h r) q t ↔ r 1 ≠ 0 ∧ q = base J h r ∧ t = [] := by
  rw [exitCode,branch_iff hj fit]
  by_cases z : r 1 = 0
  · simp only [if_pos z,z,ne_eq,not_true_eq_false,false_and]
    exact iff_false_intro (fun v => by cases v)
  · rw [if_neg z,and_iff_right z]
    exact exact_iff (idles x _) rfl

theorem program_iff {c : Code} (room : width c ≤ J) (hj : 1 ≤ J)
    (h : 0 < L) (fit : n < 2^L) :
    (∃ q, Run x (program J c) (base J h (fun _ => 0)) q t) ↔ Accept c (2^L) x t := by
  constructor
  · rintro ⟨q,m⟩
    rw [program,then_iff (start_run J h x fit) rfl,seq_iff] at m
    obtain ⟨_,_,_,g,b,rfl⟩ := m
    obtain ⟨s,u,rfl⟩ := restores c room (fits_init fit) g
    obtain ⟨pos,_,rfl⟩ := (exit_iff hj (fit_after h u (fits_init fit))).mp b
    rw [List.append_nil]
    exact ⟨s,u,pos⟩
  · rintro ⟨s,u,pos⟩
    refine ⟨base J h s,?_⟩
    rw [program,then_iff (start_run J h x fit) rfl,seq_iff]
    exact ⟨_,t,[],construct h u (fits_init fit) room,
      (exit_iff hj (fit_after h u (fits_init fit))).mpr ⟨pos,rfl,rfl⟩,(List.append_nil _).symm⟩

#print axioms program_iff
end FirstBatch.VI.Sweep
