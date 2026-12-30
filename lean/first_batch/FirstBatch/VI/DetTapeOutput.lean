import FirstBatch.VI.DetTape
import FirstBatch.VI.TapeOutput

/-! # VI. A deterministic transducer with a binary address-track output

For output computations the packed state must distinguish terminal
configurations. The encoding therefore never collapses a final state to 1.
The extra state 0 is reserved for initializing the head. -/

namespace FirstBatch.VI.DetTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Sweep

variable {A : Machine} {n v : ℕ} {x : Tape n} {q r : A.Config n}
  {s t : List (Fin n)}

def pack (A : Machine) (n : ℕ) (u : Raw) := u.pack (A.radix n)

def packed (A : Machine) (n : ℕ) (q : A.Config n) := pack A n (A.raw n q)

def test (A : Machine) (n s : ℕ) : ℕ :=
  if s = 0 then 1 else
    if (Raw.unpack (A.radix n) s).ctrl ∈ A.finalCodes then 0 else 1

def advance (A : Machine) (n s : ℕ) : ℕ :=
  if s = 0 then pack A n ⟨0,1,0,0⟩ else
    seek A (pack A) n (Raw.unpack (A.radix n) s) none A.rules

def result (A : Machine) (n s : ℕ) : ℕ := (Raw.unpack (A.radix n) s).addr

lemma pack_arithmetic (A : Machine) : Arithmetic (pack A) := by
  intro f hf
  have h := A.radix_num
  exact (Num.k 3).add ((h.mul ((h.mul
    ((h.mul hf.1).add hf.2.1)).add hf.2.2.1)).add hf.2.2.2)

lemma binary {F : ℕ → ℕ → ℕ} (h : Num (fun e => F e.length e.here)) : Binary F := by
  intro _ _ ha hb
  obtain ⟨t,ht⟩ := h
  obtain ⟨a,ha⟩ := (Well.regs ha hb (Num.k 0)).eval t
  exact ⟨a,fun e => (ha e).trans (ht _)⟩

lemma test_term (A : Machine) : Binary (test A) :=
  binary ((state.eq (Num.k 0)).pick (Num.k 1)
    ((contains (raw_fields A).1 A.finalCodes).pick (Num.k 0) (Num.k 1)))

lemma advance_term (A : Machine) : Binary (advance A) :=
  binary ((state.eq (Num.k 0)).pick (pack_arithmetic A initial_fields)
    (seek_num (A:=A) (pack_arithmetic A) (raw_fields A) none A.rules))

lemma result_term (A : Machine) : Binary (result A) :=
  binary (raw_fields A).2.2.2

def program (A : Machine) (d : ℕ) : Loop :=
  ⟨d,test A,advance A,result A,test_term A,advance_term A,result_term A⟩

lemma packed_pos (A : Machine) (q : A.Config n) : packed A n q ≠ 0 := by
  unfold packed pack Raw.pack
  omega

lemma packed_lt (A : Machine) (q : A.Config n) : packed A n q < A.bound n := by
  obtain ⟨a,b,c⟩ := A.raw_fit n q
  have hu : (A.raw n q).ctrl ≤ A.controls := Nat.le_of_lt_succ q.1.isLt
  have h := Nat.add_le_add (Nat.mul_le_mul_left (A.radix n) hu) (Nat.le_of_lt a)
  have w := Nat.add_le_add (Nat.mul_le_mul_left (A.radix n) h) (Nat.le_of_lt b)
  have j := Nat.add_le_add (Nat.mul_le_mul_left (A.radix n) w) (Nat.le_of_lt c)
  unfold packed pack Raw.pack Machine.bound
  omega

lemma unpacked (A : Machine) (q : A.Config n) :
    Raw.unpack (A.radix n) (packed A n q) = A.raw n q := by
  obtain ⟨a,b,c⟩ := A.raw_fit n q
  exact Raw.back _ _ a b c

lemma test_eq (A : Machine) (q : A.Config n) :
    test A n (packed A n q) = 0 ↔ A.accepts n q := by
  rw [test,if_neg (packed_pos A q),unpacked,← A.marked n q]
  simp

lemma advance_eq (hd : Deterministic A) (h : A.goes n q none r) :
    advance A n (packed A n q) = packed A n r := by
  obtain ⟨_,a,ha,hs,hv,he,rfl⟩ := h
  have h₀ := seek_exact hd ha ((A.match_view n q a).mpr ⟨hs,hv⟩) he (pack A)
  rw [advance,if_neg (packed_pos A q),unpacked,h₀,A.raw_step]
  rfl

lemma result_eq (A : Machine) (q : A.Config n) :
    result A n (packed A n q) = addressOf q.2.2.2 := by
  rw [result,unpacked]
  rfl

lemma advance_start (A : Machine) (n : ℕ) : advance A n 0 = packed A n (A.start n) := by
  simp [advance,packed,Machine.raw,Machine.start,address_zero]

lemma outputs_run {d : ℕ} (hd : Deterministic A) (hb : A.bound n ≤ (n+2)^d)
    (h : Outputs A n q v) : (program A d).Run n (packed A n q) v := by
  have hh (r : A.Config n) : packed A n r < (program A d).space n :=
    Nat.lt_of_lt_of_le (packed_lt A r) hb
  induction h with
  | @done q he =>
    rw [← result_eq A q]
    exact .stop (hh q) ((test_eq A q).mpr he)
  | @step q r v e _ ih =>
    refine .step (hh q) (mt (test_eq A q).mp e.1) ?_
    change (program A d).Run n (advance A n (packed A n q)) v
    rw [advance_eq hd e]
    exact ih

lemma outputs_logMap {K : ℕ → ℕ} (hd : Deterministic A)
    (h : ∀ n, Outputs A n (A.start n) (K n)) : LogMap K := by
  obtain ⟨d,hd'⟩ := A.bound_poly
  refine ⟨program A d,fun n => ?_⟩
  have hb : 0 < (program A d).space n := Nat.pow_pos (by omega)
  refine .step hb (by change test A n 0 ≠ 0; simp [test]) ?_
  change (program A d).Run n (advance A n 0) (K n)
  rw [advance_start]
  exact outputs_run hd (hd' n) (h n)

end FirstBatch.VI.DetTape

namespace FirstBatch.VI.Sweep

theorem TapeMap.logMap {K : ℕ → ℕ} (h : TapeMap K) : LogMap K := by
  obtain ⟨A,hd,_,ho⟩ := h
  exact DetTape.outputs_logMap hd ho

#print axioms TapeMap.logMap

end FirstBatch.VI.Sweep
