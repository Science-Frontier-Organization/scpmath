import FirstBatch.VI.TwoWay

/-!
# VI §8.2. Arithmetic coding of the two-head machine

The inner block is the archival three-digit work-tape code. The outer
block appends the independent input position and the two extra tracks.
Only the inner block's control is drawn from a length-independent alphabet.
-/

namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift
open Classical
noncomputable section

namespace Arithmetic

variable {Q : Type} [Finite Q] {n : ℕ}

def index (q : Q) : ℕ := by
  letI := Fintype.ofFinite Q
  exact ((Fintype.equivFin Q) q).val

lemma index_injective : Function.Injective (index (Q := Q)) := by
  letI := Fintype.ofFinite Q
  exact fun _ _ h => (Fintype.equivFin Q).injective (Fin.ext h)

def size (Q : Type) [Finite Q] : ℕ := by
  letI := Fintype.ofFinite Q
  exact Fintype.card Q

lemma index_lt (q : Q) : index q < size Q := by
  letI := Fintype.ofFinite Q
  exact ((Fintype.equivFin Q) q).isLt

def listWhere {α : Type} [Finite α] (p : α → Prop) : List α := by
  letI := Fintype.ofFinite α
  exact (Finset.univ.filter p).toList

lemma listWhere_mem {α : Type} [Finite α] (p : α → Prop) (x : α) :
    x ∈ listWhere p ↔ p x := by simp [listWhere]

def finals (M : TM Q) := (listWhere M.final).map index

theorem final_iff (M : TM Q) (q : Q) : index q ∈ finals M ↔ M.final q := by
  simp only [finals, List.mem_map, listWhere_mem, index_injective.eq_iff, exists_eq_right]

def radix (M : TM Q) (n : ℕ) := 2^(span M.multiplier n)

omit [Finite Q] in
lemma radix_num (M : TM Q) : Num (fun e => radix M e.length) :=
  Machine.radix_num ⟨0, M.multiplier, [], []⟩

structure Digits where
  cell : Raw
  pos : ℕ
  mark : ℕ
  count : ℕ

def Digits.outer (z : Digits) (r : ℕ) : Raw := ⟨z.cell.pack r, z.pos, z.mark, z.count⟩
def Digits.pack (z : Digits) (r : ℕ) := (z.outer r).pack r

def unpack (r k : ℕ) : Digits :=
  let a := Raw.unpack r k
  ⟨Raw.unpack r a.ctrl, a.head, a.work, a.addr⟩

def raw (M : TM Q) (s : M.State n) : Digits :=
  ⟨⟨index s.ctrl, 2^s.head.val, addressOf s.work, addressOf s.addr⟩,
    s.pos.val, addressOf s.mark, addressOf s.count⟩

def encode (M : TM Q) (n : ℕ) (z : Digits) :=
  if z.cell.ctrl ∈ finals M then 1 else z.pack (radix M n)

def code (M : TM Q) (s : M.State n) := encode M n (raw M s)

theorem code_one (M : TM Q) (s : M.State n) : code M s = 1 ↔ M.final s.ctrl := by
  simp only [code, encode, raw, final_iff]
  split <;> simp_all [Digits.pack, Raw.pack]
  omega

omit [Finite Q] in
lemma head_lt (M : TM Q) (s : M.State n) : 2^s.head.val < radix M n :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr s.head.isLt

omit [Finite Q] in
lemma pos_lt (M : TM Q) (s : M.State n) : s.pos.val < radix M n :=
  Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.pos.isLt) (address_room M.multiplier n)

theorem code_live (M : TM Q) (s : M.State n) (h : ¬M.final s.ctrl) :
    3 ≤ code M s ∧ unpack (radix M n) (code M s) = raw M s := by
  have no : (raw M s).cell.ctrl ∉ finals M := mt (final_iff M s.ctrl).mp h
  rw [code, encode, if_neg no]
  refine ⟨Nat.le_add_right .., ?_⟩
  rw [Digits.pack, unpack,
    Raw.back _ _ (pos_lt M s) (addr_lt s.mark) (addr_lt s.count)]
  simp only [Digits.outer, Raw.back (raw M s).cell (radix M n) (head_lt M s) (addr_lt s.work) (addr_lt s.addr)]

def limit (r c : ℕ) := 4 + (r*(r*(r*c + r) + r) + r)

lemma pack_lt (u : Raw) {r c : ℕ} (hc : u.ctrl < c)
    (hh : u.head < r) (hw : u.work < r) (ha : u.addr < r) : u.pack r < limit r c := by
  have h := Nat.add_le_add (Nat.mul_le_mul_left r hc.le) hh.le
  have w := Nat.add_le_add (Nat.mul_le_mul_left r h) hw.le
  have j := Nat.add_le_add (Nat.mul_le_mul_left r w) ha.le
  unfold Raw.pack limit
  omega

def capacity (M : TM Q) (n : ℕ) := limit (radix M n) (limit (radix M n) (size Q))

lemma capacity_pos (M : TM Q) (n : ℕ) : 0 < capacity M n := by
  unfold capacity limit
  omega

theorem code_fit (M : TM Q) (s : M.State n) : code M s < capacity M n := by
  unfold code encode
  split
  · unfold capacity limit
    omega
  have hc := pack_lt (raw M s).cell (index_lt s.ctrl) (head_lt M s)
    (addr_lt s.work) (addr_lt s.addr)
  exact pack_lt ((raw M s).outer (radix M n)) hc (pos_lt M s)
    (addr_lt s.mark) (addr_lt s.count)

lemma poly_limit {r c : ℕ → ℕ} (hr : Poly r) (hc : Poly c) :
    Poly (fun n => limit (r n) (c n)) :=
  (Poly.konst 4).add ((hr.mul ((hr.mul ((hr.mul hc).add hr)).add hr)).add hr)

theorem poly_capacity (M : TM Q) : Poly (capacity M) := by
  have r : Poly (radix M) := bit_poly M.multiplier
  exact poly_limit r (poly_limit r (Poly.konst (size Q)))

end Arithmetic
end
end FirstBatch.VI.Textbook.TM
