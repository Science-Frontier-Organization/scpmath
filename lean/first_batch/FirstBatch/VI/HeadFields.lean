import FirstBatch.VI.HeadPacked

/-!
# VI §8.2. Observation and update on a packed configuration

Input coordinates use ordinary integers, while a work-head coordinate i
is stored as 2^i. The input endpoint n is a legal position. A query
at that position returns false by the definition of `bits`.
-/

namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift
open Classical
noncomputable section

namespace Arithmetic

variable {Q : Type} [Finite Q] {n : ℕ}

def Digits.see (z : Digits) (r n : ℕ) (b : Bool) : Seen :=
  ⟨z.cell.see r n, digit z.mark z.cell.head, digit z.count z.cell.head,
    decide (z.pos = 0), decide (z.pos = n), b⟩

def inputStep (n i : ℕ) : Motion → ℕ
  | .stay => i
  | .left => i - 1
  | .right => min (i+1) n

lemma input_ok (i : Fin (n+1)) (m : Motion) :
    inputStep n i.val m = (headStep i m).val := by
  cases m <;> rfl

def Digits.update (z : Digits) (r n : ℕ) (e : Edit Q) : Digits :=
  ⟨⟨index e.ctrl, adjust r z.cell.head e.motion, replaceBit z.cell.work z.cell.head e.work,
      replaceBit z.cell.addr z.cell.head e.addr⟩, inputStep n z.pos e.input,
    replaceBit z.mark z.cell.head e.mark, replaceBit z.count z.cell.head e.count⟩

theorem raw_seen (M : TM Q) (s : M.State n) (x : Tape n) :
    (raw M s).see (radix M n) n (bits x (raw M s).pos) = s.see x := by
  have hc : (raw M s).cell.see (radix M n) n = (s.see x).cell :=
    Machine.raw_view ⟨0,M.multiplier,[],[]⟩ n (0,s.head,s.work,s.addr)
  rw [Digits.see, hc]
  simp only [raw, digit_correct]
  rfl

theorem raw_update (M : TM Q) (s : M.State n) (e : Edit Q) :
    (raw M s).update (radix M n) n e = raw M (s.go e) := by
  simp only [Digits.update, raw, radix, Cfg.go, write_ok, move_ok, input_ok]

def initial (M : TM Q) : Digits := ⟨⟨index M.start, 1, 0, 0⟩, 0, 0, 0⟩

theorem initial_ok (M : TM Q) (n : ℕ) : initial M = raw M (M.init n) := by
  simp only [initial, raw, init, Nat.pow_zero, address_zero, Fin.val_zero]

structure FixedDigits (f : Env → Digits) : Prop where
  cell : Fields (fun a => (f a).cell)
  pos : Num (fun a => (f a).pos)
  mark : Num (fun a => (f a).mark)
  count : Num (fun a => (f a).count)

variable {r j : Env → ℕ} {z : Env → Raw} {f : Env → Digits}

lemma pack_num (hr : Num r) (hz : Fields z) :
    Num (fun a => (z a).pack (r a)) :=
  (Num.k 3).add ((hr.mul ((hr.mul ((hr.mul hz.1).add hz.2.1)).add hz.2.2.1)).add hz.2.2.2)

lemma unpack_fields (hr : Num r) (hj : Num j) :
    Fields (fun a => Raw.unpack (r a) (j a)) := by
  have u := hj.sub (Num.k 3)
  exact ⟨((u.div hr).div hr).div hr, ((u.div hr).div hr).mod hr, (u.div hr).mod hr, u.mod hr⟩

lemma unpack_fixed (hr : Num r) (hj : Num j) :
    FixedDigits (fun a => unpack (r a) (j a)) := by
  have g := unpack_fields hr hj
  exact ⟨unpack_fields hr g.1, g.2.1, g.2.2.1, g.2.2.2⟩

lemma initial_fixed (M : TM Q) : FixedDigits (fun _ => initial M) :=
  ⟨⟨Num.k _, Num.k 1, Num.k 0, Num.k 0⟩, Num.k 0, Num.k 0, Num.k 0⟩

lemma encode_num (M : TM Q) (hf : FixedDigits f) :
    Num (fun a => encode M a.length (f a)) := by
  have h := radix_num M
  have g : Fields (fun a => (f a).outer (radix M a.length)) :=
    ⟨pack_num h hf.cell, hf.pos, hf.mark, hf.count⟩
  exact (contains hf.cell.1 (finals M)).pick (Num.k 1) (pack_num h g)

lemma input_num (hj : Num j) (m : Motion) :
    Num (fun a => inputStep a.length (j a) m) := by
  cases m with
  | stay => exact hj
  | left => exact hj.sub (Num.k 1)
  | right => exact (hj.add (Num.k 1)).min len

theorem update_fixed (hf : FixedDigits f) (hr : Num r) (e : Edit Q) :
    FixedDigits (fun a => (f a).update (r a) a.length e) := by
  obtain ⟨_,h,w,d⟩ := hf.cell
  exact ⟨⟨Num.k _, adjust_num hr h _, replace_num w h _, replace_num d h _⟩,
    input_num hf.pos _, replace_num hf.mark h _, replace_num hf.count h _⟩

theorem seen_pred (hf : FixedDigits f) (hr : Num r) (v : Seen) (b : Bool) :
    Pred (fun a => v = (f a).see (r a) a.length b) := by
  have c := view_pred hr hf.cell v.cell
  have m := boolean_pred (digit_num hf.mark hf.cell.2.1) v.mark
  have k := boolean_pred (digit_num hf.count hf.cell.2.1) v.count
  have p := boolean_pred (hf.pos.eq (Num.k 0)).dec v.first
  have t := boolean_pred (hf.pos.eq len).dec v.last
  have d := boolean_pred (Bit.k b) v.bit
  apply (c.meet (m.meet (k.meet (p.meet (t.meet d))))).equiv
  intro a
  cases v
  simp only [Digits.see, Seen.mk.injEq]

end Arithmetic
end
end FirstBatch.VI.Textbook.TM
