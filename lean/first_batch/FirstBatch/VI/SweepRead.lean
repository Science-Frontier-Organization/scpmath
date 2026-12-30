import FirstBatch.VI.SweepTransfer
import FirstBatch.VI.SweepExact

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {J L i n : ℕ}
variable {r : R} {a : ℕ} {x : Tape n} {h : 0 < L} {q : State (Aux J) ((J+1)*L)} {t : List (Fin n)}

def copyBit (J i : ℕ) : Cmd (Aux J) := .cond flag (work J i .add) idle

def read (J i : ℕ) : Cmd (Aux J) :=
  drain J i ⨾ .probe (fun _ b => (0,b)) ⨾ copyBit J i ⨾ fill J false

theorem save (hi : i ≤ J) (h : 0 < L) (x : Tape n) (r : R) (a : ℕ) (b : Bool) :
    Run x (copyBit J i) (home J h (Function.update r i 0) a b)
      (home J h (Function.update r i b.toNat) a false) [] := by
  cases b with
  | false => exact .neg rfl (idles ..)
  | true =>
    refine .pos rfl ?_
    have z : Function.update r i 0 i + 1 < 2^L := by
      rw [Function.update_self]
      exact Nat.one_lt_two_pow h.ne'
    have q := plus_run hi h x a true z
    rw [Function.update_self,Function.update_idem] at q
    exact q

theorem read_run (hi : i ≤ J) (h : 0 < L) (x : Tape n) (b : Bool) (fit : r i < 2^L) :
    Run x (read J i) (home J h r 0 b)
      (home J h (Function.update r i (bits x (r i)).toNat) 0 false) (ask n (r i)) := by
  have z : 0+r i < 2^L := by omega
  have d := drain_run hi h x b z
  rw [Nat.zero_add] at d
  rw [read,then_iff d rfl,seq_iff]
  have eq := binary (fits_address J fit)
  let p := home J h (Function.update r i 0) (r i) true
  refine ⟨_,_,[],Run.probe _ p,?_,?_⟩
  · have e : sample x (fun _ b => (0,b)) p =
        home J h (Function.update r i 0) (r i) (bits x (r i)) := by
      simp only [p,sample,home,eq]
    rw [e]
    exact join (save hi h x r _ _) (run_fill J h x _ _ _ false)
  · simp only [List.append_nil,p,home,eq]

def beginCode (J : ℕ) : Cmd (Aux J) := fill J true ⨾ collect J 0 ⨾ set (0,false)

theorem start_run (J : ℕ) (h : 0 < L) (x : Tape n) (fit : n < 2^L) :
    Run x (beginCode J) (home J h (fun _ => 0) 0 false) (home J h (init n) 0 false) [] := by
  refine join (run_fill J h x _ _ _ true) ?_
  have z : (fun _ : ℕ => 0) 0 + n < 2^L := by simpa
  have a := collect_run (J:=J) (i:=0) (Nat.zero_le _) h x false (r:=fun _ => 0) z
  simp only [Nat.zero_add] at a
  exact join a (reset x _ _)

#print axioms read_run
#print axioms start_run
end FirstBatch.VI.Sweep
