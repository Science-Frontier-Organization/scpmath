import FirstBatch.VI.HeadFields
import FirstBatch.VI.HeadSelect

/-!
# VI §8.2. Translating a two-head transition table to one arithmetic action

Only the control alphabet, the finite local observation and the finite
edit occur in the table. No row is parameterized by the input length.
-/

namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift
open Classical
noncomputable section

namespace Arithmetic

variable {Q : Type} [Finite Q] {n : ℕ}

local instance : Finite Seen := by
  let f (v : Seen) := (v.cell.work, v.cell.address, v.cell.lengthBit, v.cell.left,
    v.cell.right, v.mark, v.count, v.first, v.last, v.bit)
  apply Finite.of_injective f
  rintro ⟨⟨_,_,_,_,_⟩,_,_,_,_,_⟩ ⟨⟨_,_,_,_,_⟩,_,_,_,_,_⟩
  simp [f, and_assoc]

local instance : Finite Motion := by
  let f : Motion → Bool × Bool
    | .stay => (false,false)
    | .left => (true,false)
    | .right => (false,true)
  exact Finite.of_injective f (fun a b => by cases a <;> cases b <;> simp [f])

local instance : Finite (Edit Q) := by
  letI := Fintype.ofFinite Q
  letI := Fintype.ofFinite Motion
  let f (a : Edit Q) := (a.ctrl, a.work, a.addr, a.mark, a.count, a.motion, a.input)
  exact Finite.of_injective f (fun a b => by cases a; cases b; simp [f])

abbrev Row (Q : Type) := Q × Seen × Edit Q

local instance : Finite (Row Q) := by
  letI := Fintype.ofFinite Q
  letI := Fintype.ofFinite Seen
  letI := Fintype.ofFinite (Edit Q)
  exact Finite.of_fintype _

def rows (M : TM Q) : List (Row Q) := listWhere fun a => M.delta a.1 a.2.1 a.2.2

lemma row_mem (M : TM Q) (a : Row Q) : a ∈ rows M ↔ M.delta a.1 a.2.1 a.2.2 :=
  listWhere_mem _ a

def enabled (M : TM Q) (n : ℕ) (z : Digits) (b : Bool) (a : Row Q) :=
  z.cell.ctrl = index a.1 ∧ a.2.1 = z.see (radix M n) n b

def dest (M : TM Q) (n : ℕ) (z : Digits) (a : Row Q) :=
  encode M n (z.update (radix M n) n a.2.2)

def dispatch (M : TM Q) (n : ℕ) (z : Digits) (v : ℕ) : Action :=
  ⟨z.pos, fun b => select (enabled M n z b) (dest M n z) (rows M) v⟩

def action (M : TM Q) (a : Env) : Action :=
  if a.here = 0 then skip a.length (encode M a.length (initial M))
  else dispatch M a.length (unpack (radix M a.length) a.here) a.choice

theorem fixed (M : TM Q) : Inst (action M) := by
  have u := radix_num M
  have h := unpack_fixed u state
  apply Inst.pick (state.eq (Num.k 0)) (Inst.skip len (encode_num M (initial_fixed M)))
  refine ⟨h.pos, fun b => ?_⟩
  simp only [dispatch]
  apply select_num _ _ _ guess
  · intro r
    exact (h.cell.1.eq (Num.k (index r.1))).meet (seen_pred h u r.2.1 b)
  · intro r
    exact encode_num M (update_fixed h u r.2.2)

theorem start_action (M : TM Q) (n v : ℕ) :
    action M (regs n 0 v) = skip n (code M (M.init n)) := by
  simp only [action, regs, if_true, initial_ok M n, code]

theorem step_action (M : TM Q) {s : M.State n} (h : ¬ M.final s.ctrl) (v : ℕ) :
    action M (regs n (code M s) v) = dispatch M n (raw M s) v := by
  obtain ⟨l,e⟩ := code_live M s h
  simp only [action, regs, if_neg (by omega : code M s ≠ 0), e]

theorem enabled_iff (M : TM Q) (x : Tape n) (s : M.State n) (a : Row Q) :
    enabled M n (raw M s) (bits x (raw M s).pos) a ↔
      s.ctrl = a.1 ∧ a.2.1 = s.see x := by
  rw [enabled, raw_seen]
  exact and_congr index_injective.eq_iff Iff.rfl

theorem delta_iff (M : TM Q) (x : Tape n) (s : M.State n) (a : Row Q)
    (h : enabled M n (raw M s) (bits x (raw M s).pos) a) :
    a ∈ rows M ↔ M.delta s.ctrl (s.see x) a.2.2 := by
  obtain ⟨c,v⟩ := (enabled_iff M x s a).mp h
  rw [row_mem, ←c, v]

theorem dest_eq (M : TM Q) (s : M.State n) (a : Row Q) :
    dest M n (raw M s) a = code M (s.go a.2.2) := by
  rw [dest, raw_update, code]

end Arithmetic
end
end FirstBatch.VI.Textbook.TM
