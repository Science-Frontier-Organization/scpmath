import FirstBatch.VI.SweepBits

/-!
# Remark 3.3. A private binary clock with a local finite control

One old transition starts one round. Each clock transition sees just its
mode, the two boundary flags and its current bit. A sweep adds one from the
low end and returns the clock head to zero. An outstanding carry at the
right boundary blocks the branch. Only the specification uses natural
numbers to describe the value of a complete clock word.
-/

namespace FirstBatch.VI.ClockTrace
open Phase7B Phase7B.TapeMachine Phase6B.Shift

inductive Mode
  | ready
  | scan (carry : Bool)
  | back

inductive Action
  | delegate
  | edit (dest : Mode) (val : Bool) (move : Motion)
  | block

/-- This control, shared by all machines and lengths, has 32 entries. -/
def control : Mode → Bool → Bool → Bool → Action
  | .ready, _, _, _ => .delegate
  | .scan f, _, last, b =>
    let z := Sweep.Op.add.tick f b
    if last then
      if z.1 then .block else .edit .back z.2 .stay
    else .edit (.scan z.1) z.2 .right
  | .back, first, _, b =>
    if first then .edit .ready b .stay else .edit .back b .left

def table : List ((Mode × Bool × Bool × Bool) × Action) :=
  [Mode.ready,.scan false,.scan true,.back].flatMap fun m =>
  [false,true].flatMap fun l =>
  [false,true].flatMap fun r =>
  [false,true].flatMap fun b => [((m,l,r,b),control m l r b)]

theorem table_length : table.length = 32 := rfl

theorem table_rule (m l r b a) :
    ((m,l,r,b),a) ∈ table ↔ control m l r b = a := by
  have hm : m ∈ [Mode.ready,.scan false,.scan true,.back] := by
    cases m with
    | scan f => cases f <;> simp
    | _ => simp
  have hb (v : Bool) : v ∈ [false,true] := by cases v <;> simp
  unfold table
  simp only [List.mem_flatMap, List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,h⟩
    exact h.symm
  · exact fun h => ⟨m,hm,l,hb _,r,hb _,b,hb _,⟨rfl,rfl,rfl,rfl⟩,h.symm⟩

structure Clock (w : ℕ) where
  mode : Mode
  head : Fin w
  word : Bits w

variable {w : ℕ}

def consult (c : Clock w) :=
  control c.mode (decide (c.head.val = 0)) (decide (c.head.val+1 = w)) (c.word c.head)

/-- Applied exclusively at the end of a delegated step. -/
def beginScan (c : Clock w) : Clock w := { c with mode := .scan true }

/-- A clock-only transition never changes any component of the old machine. -/
def tick (c : Clock w) : Option (Clock w) :=
  match consult c with
  | .edit m b d => some ⟨m,headStep c.head d,write c.word c.head b⟩
  | _ => none

theorem delegates (c : Clock w) : consult c = .delegate ↔ c.mode = .ready := by
  rcases c with ⟨m,i,u⟩
  cases m <;> simp only [consult,control] <;> split_ifs <;> simp

theorem ready_quiet {c : Clock w} (h : c.mode = .ready) : tick c = none := by
  rw [tick,(delegates _).mpr h]

/-- The number is an upper bound on clock-only transitions in this pass.
A missing destination means the last cell blocks on overflow. -/
inductive Pass : Clock w → Option (Clock w) → ℕ → Prop
  | here {c k} : Pass c (some c) k
  | stop {c : Clock w} {k} : c.mode ≠ .ready → tick c = none → Pass c none k
  | step {c d t k} : tick c = some d → Pass d t k → Pass c t (k+1)

def home (h : 0 < w) (a : ℕ) : Clock w := ⟨.ready,⟨0,h⟩,Sweep.bin w a⟩

theorem write_id (u : Bits w) (i : Fin w) : write u i (u i) = u := by
  funext j
  by_cases e : j = i <;> simp [write,e]

theorem rewind (h : 0 < w) (a : ℕ) (i : Fin w) :
    Pass (w:=w) ⟨.back,i,Sweep.bin w a⟩ (some (home h a)) (i.val+1) := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero =>
    refine .step (d:=home h a) ?_ .here
    simp [tick,consult,control,home,write_id,headStep]
  | succ i ih =>
    refine .step ?_ (ih (by omega))
    simp [tick,consult,control,write_id,headStep]

def mixed (w a i : ℕ) : Bits w := fun j =>
  if j.val < i then (a+1).testBit j.val else a.testBit j.val

theorem extend (a : ℕ) (i : Fin w) :
    write (mixed w a i.val) i ((a+1).testBit i.val) = mixed w a (i.val+1) := by
  funext j
  by_cases e : j = i
  · simp [write,mixed,e]
  · have hj : j.val ≠ i.val := fun k => e (Fin.ext k)
    have d : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [write,mixed,e,d]

def sweep (a : ℕ) (i : Fin w) : Clock w :=
  ⟨.scan (Sweep.emptyLow (a+1) i.val),i,mixed w a i.val⟩

theorem sweep_rule (a : ℕ) (i : Fin w) :
    consult (sweep a i) =
      if i.val+1 = w then
        if Sweep.emptyLow (a+1) (i.val+1) then .block
        else .edit .back ((a+1).testBit i.val) .stay
      else .edit (.scan (Sweep.emptyLow (a+1) (i.val+1))) ((a+1).testBit i.val) .right := by
  have e : Sweep.Op.add.tick (Sweep.emptyLow (a+1) i.val) (a.testBit i.val) =
      (Sweep.emptyLow (a+1) (i.val+1),(a+1).testBit i.val) :=
    Sweep.Op.law .add a i.val (by simp)
  simp only [consult,sweep,control,decide_eq_true_eq,
    show mixed w a i.val i = a.testBit i.val by simp [mixed],e]

def result (h : 0 < w) (a : ℕ) : Option (Clock w) :=
  if a+1 < 2^w then some (home h (a+1)) else none

theorem sweep_pass (h : 0 < w) {a : ℕ} (ha : a < 2^w) (i : Fin w) :
    Pass (sweep a i) (result h a) (w+(w-i.val)) := by
  by_cases last : i.val+1 = w
  · have full : mixed w a (i.val+1) = Sweep.bin w (a+1) := by
      rw [last]
      funext j
      simp [mixed,Sweep.bin,j.isLt]
    have e := sweep_rule a i
    rw [if_pos last,last,Sweep.overflow ha] at e
    unfold result
    by_cases hor : a+1 < 2^w
    · rw [if_pos hor,show w+(w-i.val) = i.val+1+1 by omega]
      refine .step ?_ (rewind h _ i)
      rw [tick,e]
      simp only [decide_eq_true_eq,if_neg (Nat.not_le.mpr hor),sweep,
        headStep,extend,full]
    · rw [if_neg hor]
      apply Pass.stop (by simp [sweep])
      rw [tick,e]
      simp [Nat.le_of_not_lt hor]
  · have hlt : i.val+1 < w := by omega
    let j : Fin w := ⟨i.val+1,hlt⟩
    rw [show w+(w-i.val) = w+(w-j.val)+1 by dsimp [j]; omega]
    refine .step ?_ (sweep_pass h ha j)
    rw [tick,sweep_rule,if_neg last]
    have hj : headStep i .right = j := Fin.ext (min_eq_left (by omega))
    simp only [sweep,hj,extend,j]
termination_by w-i.val
decreasing_by omega

theorem round (h : 0 < w) {a : ℕ} (ha : a < 2^w) :
    Pass (beginScan (home h a)) (result h a) (2*w) := by
  have e : beginScan (home h a) = sweep a (⟨0,h⟩ : Fin w) := by
    simp [beginScan,home,sweep,Sweep.emptyLow_zero]
    funext j
    simp [mixed,Sweep.bin]
  rw [e,Nat.two_mul]
  exact sweep_pass h ha ⟨0,h⟩

end FirstBatch.VI.ClockTrace
