import FirstBatch.VI.SerialCode
import FirstBatch.VI.FootprintSpace

/-!
# Deterministic finite tables with a write-only output channel

The unary input has two endmarkers, counted in the read-only length.
No input datum or previous output bit is consulted. Ordinary transitions
use the no-answer rows of the table. At a send, the acknowledgement is
constant. The existing address rule suppresses out-of-range operations.
The generated programs send only to ports zero and one, in the exact
order of the desired binary output.
-/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

def response (send : Bool) : Option Bool := if send then some false else none

def emit (m : ℕ) (send : Bool) (a : ℕ) : List Bool :=
  if send then if a < m then [decide (a = 1)] else [] else []

/-- Only the control, the local view and the fixed acknowledgement change
the writable tapes. The list in the conclusion is the concatenated output
of the computation. It is never used as input to any transition. -/
inductive Writes (A : Machine) (n : ℕ) : A.Config (n+2) → List Bool → Prop
  | done {q} : A.accepts (n+2) q → Writes A n q []
  | step {q r t} (send : Bool) : A.goes (n+2) q (response send) r →
      Writes A n r t → Writes A n q (emit (n+2) send (addressOf q.2.2.2) ++ t)

def Prints (A : Machine) (n : ℕ) (t : List Bool) := Writes A n (A.start (n+2)) t

variable {A : Machine} {n : ℕ} {q r s : A.Config (n+2)} {u v : List Bool} {a b : Bool}

theorem same_step (d : Deterministic A)
    (h : A.goes (n+2) q (response a) r) (k : A.goes (n+2) q (response b) s) :
    a = b ∧ r = s := by
  obtain ⟨_,i,hi,si,vi,ei,rfl⟩ := h
  obtain ⟨_,j,hj,sj,vj,ej,rfl⟩ := k
  obtain ⟨e,f⟩ := d i hi j hj (si.trans sj.symm) (vi.trans vj.symm)
  rw [ei,ej] at e
  have eq : a = b := by cases a <;> cases b <;> simp_all [response]
  subst b
  rw [f (ei.trans ej.symm)]
  exact ⟨rfl,rfl⟩

theorem Writes.unique (d : Deterministic A) (h : Writes A n q u)
    (k : Writes A n q v) : u = v := by
  induction h generalizing v with
  | done h =>
    cases k with
    | done => rfl
    | step _ e _ => exact (e.1 h).elim
  | step a e _ ih =>
    cases k with
    | done h => exact (e.1 h).elim
    | step b f p =>
      obtain ⟨rfl,rfl⟩ := same_step d e f
      rw [ih p]

/-- The tape compiler logs addresses. At the output channel their value
is sent, and the acknowledgement never depends on n or on the bit. -/
theorem of_ports {t : List (Fin (n+2))}
    (h : (A.system (n+2)).Run (ack n) q t) (e : t = u.map (port n)) :
    Writes A n q u := by
  induction h generalizing u with
  | done h =>
    cases u with
    | nil => exact .done h
    | cons => contradiction
  | silent h _ ih =>
    rcases h with g | ⟨l,g⟩
    · exact .step false g (ih e)
    · have c := Writes.step true g (ih e)
      simpa only [emit,if_true,if_neg (not_lt.mpr l),List.nil_append] using c
  | @probe q r t i h _ ih =>
    cases u with
    | nil => contradiction
    | cons b w =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      have z := Writes.step (A:=A) (n:=n) true h.2 (ih he)
      have f : emit (n+2) true (addressOf q.2.2.2) = [b] := by
        rw [h.1]
        cases b <;> simp [emit,port]
      rwa [f] at z

open Real in
theorem space_bound (A : Machine) (n : ℕ) :
    (Footprint.bits A (n+2) : ℝ) ≤ 2 * Footprint.coefficient A * logb 2 ((n:ℝ)+2) := by
  have h := Footprint.bits_bound A (n+2)
  have l : logb 2 (((n+2 : ℕ):ℝ)+2) ≤ logb 2 (((n:ℝ)+2)^2) := by
    apply logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [logb_pow] at l
  push_cast at h l
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (Footprint.coefficient A))).trans_eq ?_
  ring

open Fetch

/-- The same finite table works for all lengths, including zero.
The stronger first component records every port number, before decoding
the ports as bits. -/
theorem compile {w : ℕ → List ℕ} (len : LogMap (fun n => (w n).length))
    (idx : LogMap (address w)) :
    ∃ A : Machine, Deterministic A ∧ ∀ n,
      Accepted A (ack n) ((encode (w n)).map (port n)) ∧
      ∀ t, Prints A n t ↔ t = encode (w n) := by
  obtain ⟨Q,h⟩ := idx
  obtain ⟨S⟩ := spec_exists Q
  obtain ⟨d,b⟩ := room_poly S len
  let J := max (width (code S)) 1
  let T := build J (code S) d
  have det : Deterministic T := build_det (code_det S)
  refine ⟨T,det,fun n => ?_⟩
  have fit : (n+2)^d ≤ 2^(span d (n+2)) :=
    (Nat.pow_le_pow_left (by omega : n+2 ≤ n+2+2) _).trans (Sweep.space d (n+2))
  have p : Accepted T (ack n) ((encode (w n)).map (port n)) :=
    (build_iff (le_max_left ..) (le_max_right ..) d _ _).mpr (print_exec S h (b n _ fit))
  have z := of_ports p rfl
  exact ⟨p,fun t => ⟨fun r => Writes.unique det r z,fun ht => ht.symm ▸ z⟩⟩

#print axioms space_bound
#print axioms compile
end FirstBatch.VI.Serial
