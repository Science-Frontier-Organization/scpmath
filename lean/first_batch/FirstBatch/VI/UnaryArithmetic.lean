import FirstBatch.VI.UnaryOutput
import FirstBatch.VI.HeadCompile
import FirstBatch.VI.DetTapeOutput

/-!
# VI, page 9. A binary length loop simulating a unary transducer

On input 1^n the input head reads true exactly below n. We use the
fixed table of the language compiler but retain the packed contents of
all tracks at final states, so their address word can be read out.
-/

namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Arithmetic
open Classical
noncomputable section

namespace Unary

variable {Q : Type} [Finite Q] {n : ℕ}

def packed (M : TM Q) (s : M.State n) := (raw M s).pack (radix M n)

lemma positive (M : TM Q) (s : M.State n) : packed M s ≠ 0 := by
  unfold packed Digits.pack Raw.pack
  omega

lemma not_sink (M : TM Q) (s : M.State n) : packed M s ≠ 2 := by
  unfold packed Digits.pack Raw.pack
  omega

lemma fit (M : TM Q) (s : M.State n) : packed M s < capacity M n := by
  have hc := pack_lt (raw M s).cell (index_lt s.ctrl) (head_lt M s)
    (addr_lt s.work) (addr_lt s.addr)
  exact pack_lt ((raw M s).outer (radix M n)) hc (pos_lt M s)
    (addr_lt s.mark) (addr_lt s.count)

lemma back (M : TM Q) (s : M.State n) : unpack (radix M n) (packed M s) = raw M s := by
  rw [packed, Digits.pack, unpack,
    Raw.back _ _ (pos_lt M s) (addr_lt s.mark) (addr_lt s.count)]
  simp only [Digits.outer, Raw.back (raw M s).cell (radix M n) (head_lt M s)
    (addr_lt s.work) (addr_lt s.addr)]

def target (M : TM Q) (n : ℕ) (z : Digits) (a : Row Q) :=
  (z.update (radix M n) n a.2.2).pack (radix M n)

def next (M : TM Q) (n : ℕ) (z : Digits) (b : Bool) :=
  select (enabled M n z b) (target M n z) (rows M) 0

def test (M : TM Q) (n j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 2 then 1 else
    if (unpack (radix M n) j).cell.ctrl ∈ finals M then 0 else 1

def advance (M : TM Q) (n j : ℕ) :=
  if j = 0 then (initial M).pack (radix M n) else if j = 2 then 2 else
    let z := unpack (radix M n) j
    if z.pos < n then next M n z true else next M n z false

def result (M : TM Q) (n j : ℕ) := (unpack (radix M n) j).cell.addr

lemma full_num {z : Env → Digits} {r : Env → ℕ} (hz : FixedDigits z) (hr : Num r) :
    Num (fun a => (z a).pack (r a)) := by
  have outer : Fields (fun a => (z a).outer (r a)) :=
    ⟨pack_num hr hz.cell, hz.pos, hz.mark, hz.count⟩
  exact pack_num hr outer

lemma next_num (M : TM Q) {z : Env → Digits} (hz : FixedDigits z) (b : Bool) :
    Num (fun a => next M a.length (z a) b) := by
  have h := radix_num M
  unfold next
  apply select_num _ _ _ (Num.k 0)
  · intro r
    exact (hz.cell.1.eq (Num.k (index r.1))).meet (seen_pred hz h r.2.1 b)
  · intro r
    exact full_num (update_fixed hz h r.2.2) h

lemma test_term (M : TM Q) : Binary (test M) :=
  DetTape.binary ((state.eq (Num.k 0)).pick (Num.k 1)
    ((state.eq (Num.k 2)).pick (Num.k 1)
      ((contains (unpack_fixed (radix_num M) state).cell.1 (finals M)).pick (Num.k 0) (Num.k 1))))

lemma advance_term (M : TM Q) : Binary (advance M) := by
  have h := radix_num M
  have z := unpack_fixed h state
  apply DetTape.binary
  exact (state.eq (Num.k 0)).pick (full_num (initial_fixed M) h)
    ((state.eq (Num.k 2)).pick (Num.k 2)
      ((z.pos.lt len).pick (next_num M z true) (next_num M z false)))

omit [Finite Q] in
lemma result_term (M : TM Q) : Binary (result M) :=
  DetTape.binary (unpack_fixed (radix_num M) state).cell.2.2.2

def program (M : TM Q) (d : ℕ) : Loop :=
  ⟨d, test M, advance M, result M, test_term M, advance_term M, result_term M⟩

end Unary
end
end FirstBatch.VI.Textbook.TM
