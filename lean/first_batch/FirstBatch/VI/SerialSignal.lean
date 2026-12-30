import FirstBatch.VI.SerialTable

/-! Read a requested word of a serial stream, without storing the stream.
A signal is 0 on a silent step, 1 on a zero bit and 2 on a one bit.
A positive counter j targets word j-1. It decreases on each delimiter
and stays zero after that word. Only one bits seen at j=1 count. -/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

namespace Reader
open DetTape

def tally : ℕ → List Bool → ℕ
  | _, [] => 0
  | j, false::t => tally (j-1) t
  | j, true::t => (if j=1 then 1 else 0) + tally j t

@[simp] lemma tally_zero (t) : tally 0 t = 0 := by
  induction t with
  | nil => rfl
  | cons b t ih => cases b <;> simp [tally,ih]

lemma tally_chunk (a j t) :
    tally j (chunk a ++ t) = (if j=1 then a else 0) + tally (j-1) t := by
  induction a with
  | zero => simp [chunk,tally]
  | succ a ih =>
    rw [show chunk (a+1) = true::chunk a by simp [chunk,List.replicate_succ]]
    rw [List.cons_append,tally,ih]
    split_ifs <;> omega

theorem tally_encode (w : List ℕ) (j) : tally (j+1) (encode w) = atWord w j := by
  induction w generalizing j with
  | nil => simp [encode,tally,atWord]
  | cons a w ih =>
    change tally (j+1) (chunk a ++ encode w) = _
    rw [tally_chunk]
    cases j <;> simp [ih,atWord]

def next (A : Machine) (n p : ℕ) :=
  if advance A n p = 2 then
    seek A (pack A) n (Raw.unpack (A.radix n) p) (some false) A.rules
  else advance A n p

def signal (A : Machine) (n p : ℕ) :=
  if advance A n p = 2 then
    if result A n p < n then (if result A n p = 1 then 2 else 1) else 0
  else 0

def idx (v j : ℕ) := if v = 1 then j-1 else j
def inc (v j : ℕ) := if v = 2 then if j = 1 then 1 else 0 else 0

lemma next_term (A : Machine) : Binary (next A) := by
  have h := advance_term A len state
  intro _ _ ha hb
  exact DetTape.binary (F:=next A) ((h.eq (Num.k 2)).pick
    (seek_num (A:=A) (pack_arithmetic A) (raw_fields A) (some false) A.rules) h) ha hb

lemma signal_term (A : Machine) : Binary (signal A) :=
  fun a b =>
    let r := result_term A a b
    (((advance_term A a b).eq (Num.k 2)).pick
      ((r.lt a).pick ((r.eq (Num.k 1)).pick (Num.k 2) (Num.k 1)) (Num.k 0)) (Num.k 0))

lemma idx_term : Binary idx :=
  fun a b => (a.eq (Num.k 1)).pick (b.sub (Num.k 1)) b

lemma inc_term : Binary inc :=
  fun a b => (a.eq (Num.k 2)).pick
    ((b.eq (Num.k 1)).pick (Num.k 1) (Num.k 0)) (Num.k 0)

variable {A : Machine} {m : ℕ} {q r : A.Config m} {b : Bool}

theorem transmit (d : Deterministic A) (h : A.goes m q (response b) r) :
    next A m (packed A m q) = packed A m r ∧
    signal A m (packed A m q) =
      if b then if addressOf q.2.2.2 < m then
        (if addressOf q.2.2.2 = 1 then 2 else 1) else 0 else 0 := by
  cases b with
  | false =>
    have u := advance_eq d (show A.goes m q none r from h)
    have ne : packed A m r ≠ 2 := by unfold packed DetTape.pack Raw.pack;omega
    simp only [next,signal,u,if_neg ne,Bool.false_eq_true,if_false,and_self]
  | true =>
    obtain ⟨_,a,ha,hs,hv,he,rfl⟩ := h
    change a.answer = some false at he
    have g := (A.match_view m q a).mpr ⟨hs,hv⟩
    have u := seek_exact d ha g he (pack A)
    rw [A.raw_step] at u
    have e : advance A m (packed A m q) = 2 := by
      rw [advance,if_neg (packed_pos A q),unpacked,no_silent d ha g he]
    rw [next,signal,e,if_pos rfl,if_pos rfl,if_pos rfl,result_eq,unpacked]
    exact ⟨u,rfl⟩

theorem reading (d : Deterministic A) (h : A.goes m q (response b) r)
    (j : ℕ) (t : List Bool) :
    let v := signal A m (packed A m q)
    let ys := emit m b (addressOf q.2.2.2)
    idx v j ≤ j ∧ inc v j ≤ ys.length ∧
      tally j (ys ++ t) = inc v j + tally (idx v j) t := by
  dsimp only
  rw [(transmit d h).2]
  cases b
  · simp [idx,inc,emit]
  · by_cases e : addressOf q.2.2.2 < m
    · by_cases g : addressOf q.2.2.2 = 1
      · simp only [emit,if_true,if_pos e,if_pos g,decide_eq_true g,idx,inc,
          List.length_cons,List.length_nil,List.singleton_append,tally]
        split_ifs <;> omega
      · simp [emit,e,g,idx,inc,tally]
    · simp [emit,e,idx,inc]

end Reader
end FirstBatch.VI.Serial
