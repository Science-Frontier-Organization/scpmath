import FirstBatch.VI.Simulate
import Mathlib.Data.List.FinRange

/-!
# VI, Lemma 4.7 and Remark 6.9 — finite control for the short inputs

The machine stores the prefix already read as an ordinary state number.
For a cutoff N its table of actions involves only the finitely many
pairs (length, state) with length < N and state < bound N. The table is
compiled to the existing first-order register syntax. Each input cell
is queried once, in increasing order, including on a rejecting input.
-/

namespace FirstBatch.VI.DetTable
open Phase7B Phase7B.Uniform Phase7B.Probe
noncomputable section

/-- A finite lookup. The default action rejects without querying. -/
def lookup (key : Env → Nat) (line : Nat → Env → Action) : Nat → Env → Action
  | 0, e => Probe.skip e.length 2
  | m+1, e => if key e = m then line m e else lookup key line m e

theorem lookup_inst {key : Env → Nat} {line : Nat → Env → Action}
    (hk : Num key) (h : ∀ i, Inst (line i)) (m : Nat) : Inst (lookup key line m) := by
  induction m with
  | zero => exact Inst.skip len (Num.k 2)
  | succ m ih => exact Inst.pick (hk.eq (Num.k m)) (h m) ih

theorem lookup_get (key : Env → Nat) (line : Nat → Env → Action)
    (e : Env) {m : Nat} (h : key e < m) : lookup key line m e = line (key e) e := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [lookup]
    split
    · next j => rw [j]
    · exact ih (by omega)

/-- Start with a delimiter so leading zeros are retained. -/
def raw : List Bool → Nat
  | [] => 1
  | b :: w => 2 * raw w + b.toNat

theorem raw_pos (w : List Bool) : 0 < raw w := by
  induction w with
  | nil => decide
  | cons b w ih => rw [raw]; omega

theorem raw_lt (w : List Bool) : raw w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [raw,List.length_cons,Nat.pow_succ _ (w.length+1)]
    cases b <;> simp <;> omega

theorem raw_inj {u v : List Bool} (e : raw u = raw v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => have := raw_pos v; simp only [raw] at e; omega
  | cons a u ih =>
    cases v with
    | nil => have := raw_pos u; simp only [raw] at e; omega
    | cons b v =>
      have eq : a = b ∧ raw u = raw v := by
        cases a <;> cases b <;> simp [raw] at e ⊢ <;> omega
      rw [eq.1,ih eq.2]

/-- States 1 and 2 are reserved for acceptance and rejection. -/
def code (w : List Bool) := if w = [] then 0 else raw w + 3

theorem code_inj : Function.Injective code := by
  intro u v h
  unfold code at h
  split at h <;> split at h
  · simp_all
  · omega
  · omega
  · exact raw_inj (by omega)

theorem code_live (w : List Bool) : live (code w) := by
  unfold live code
  split <;> omega

def bound (N : Nat) := 2^(N+1)+3

theorem code_lt {w : List Bool} {N} (h : w.length ≤ N) : code w < bound N := by
  have e := Nat.lt_of_lt_of_le (raw_lt w) (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.succ_le_succ h))
  unfold code bound
  split <;> omega

def decode : Nat → List Bool := Function.invFun code

@[simp] theorem decode_code (w : List Bool) : decode (code w) = w :=
  Function.leftInverse_invFun code_inj w

open Classical in
def answerState (f : Language) (n : Nat) (w : List Bool) :=
  if ∃ x : Tape n, List.ofFn x = w ∧ f n x then 1 else 2

open Classical in
theorem answer_spec (f : Language) {n} (x : Tape n) :
    answerState f n (List.ofFn x) = if f n x then 1 else 2 := by
  have e : (∃ y : Tape n, List.ofFn y = List.ofFn x ∧ f n y) ↔ f n x := by
    refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
    rintro ⟨y,h,g⟩
    have a : y = x := by
      funext i
      have hi : i.val < (List.ofFn y).length := by simp
      have k : (List.ofFn y)[i.val] = x i := by simp only [h,List.getElem_ofFn]
      exact (List.getElem_ofFn hi).symm.trans k
    exact a ▸ g
  simp only [answerState,e]

def line (f : Language) (n q : Nat) : Action :=
  let w := decode q
  if w.length < n then ⟨w.length,fun b => code (w ++ [b])⟩
  else Probe.skip n (answerState f n w)

/-- The compiled description uses N and the (constant) alphabet of
finite table entries. Neither the language nor a length oracle is a
register of the resulting program. -/
def table (N : Nat) (f : Language) : Env → Action :=
  lookup Env.length (fun n => lookup Env.here (fun q _ => line f n q) (bound N)) N

theorem table_inst (N : Nat) (f : Language) : Inst (table N f) := by
  unfold table
  apply lookup_inst len
  intro n
  apply lookup_inst state
  intro q
  exact ⟨Num.k (line f n q).atBit,fun b => Num.k ((line f n q).send b)⟩

variable {N n i : Nat} {f : Language}

theorem table_get (hn : n < N) {w : List Bool} (hw : w.length ≤ n) (v : Nat) :
    table N f (regs n (code w) v) = line f n (code w) := by
  unfold table
  rw [lookup_get _ _ _ (show (regs n (code w) v).length < N from hn)]
  rw [lookup_get _ _ _ (show (regs n (code w) v).here < bound N from
    code_lt (Nat.le_trans hw (Nat.le_of_lt hn)))]
  rfl

def past (x : Tape n) (i : Nat) := (List.ofFn x).take i

theorem past_length (x : Tape n) (hi : i ≤ n) : (past x i).length = i := by
  simp [past,Nat.min_eq_left hi]

theorem past_succ (x : Tape n) (hi : i < n) :
    past x (i+1) = past x i ++ [x ⟨i,hi⟩] := by
  have h : i < (List.ofFn x).length := by simpa
  rw [past,past,List.take_succ_eq_append_getElem h,List.getElem_ofFn]

theorem table_read (hn : n < N) (x : Tape n) (hi : i < n) (v : Nat) :
    table N f (regs n (code (past x i)) v) =
      ⟨i,fun b => code (past x i ++ [b])⟩ := by
  have l := past_length x (Nat.le_of_lt hi)
  rw [table_get hn (Nat.le_trans (Nat.le_of_eq l) (Nat.le_of_lt hi))]
  simp only [line,decode_code,l,if_pos hi]

open Classical in
theorem table_end (hn : n < N) (x : Tape n) (v : Nat) :
    table N f (regs n (code (past x n)) v) =
      Probe.skip n (if f n x then 1 else 2) := by
  have h : past x n = List.ofFn x := List.take_of_length_le (by simp)
  rw [table_get hn (Nat.le_of_eq (past_length x (Nat.le_refl _))),h]
  simp only [line,decode_code,List.length_ofFn,lt_self_iff_false,if_false,answer_spec]

end
end FirstBatch.VI.DetTable
