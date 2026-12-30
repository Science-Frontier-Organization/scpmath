import FirstBatch.VI.SweepNetwork

/-!
# A sequential format for layered AC⁰[2] circuits

The header gives depth, number of used inputs and width. Increasing levels
start with level zero (the output). Each level lists exactly `slots` gates
in order. A row gives kind, arity, input number, four truth-table entries,
then the sources of ports 0 through `slots+1`. This includes both ports of
a binary gate even at width one. Unused slots and out-of-range sources have
the same zero semantics as `Network.Net.fire`.
-/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

noncomputable section

def col : Field → ℕ
  | .kind => 0
  | .arity => 1
  | .wire => 2
  | .value false false => 3
  | .value false true => 4
  | .value true false => 5
  | .value true true => 6

def cell (C : Net) (k p r : ℕ) :=
  if r < 1 then C.get (.field .kind) k p 0 else
  if r < 2 then C.get (.field .arity) k p 0 else
  if r < 3 then C.get (.field .wire) k p 0 else
  if r < 4 then C.get (.field (.value false false)) k p 0 else
  if r < 5 then C.get (.field (.value false true)) k p 0 else
  if r < 6 then C.get (.field (.value true false)) k p 0 else
  if r < 7 then C.get (.field (.value true true)) k p 0 else
  C.get .source k p (r-7)

def pos (s k p r : ℕ) := 3 + ((s+9) * (s*k+p) + r)
def count (d s : ℕ) := 3 + (s+9) * (s*(d+1))

def entry (d : ℕ) (C : Net) (i : ℕ) :=
  let t := i-3
  let g := t / (C.slots+9)
  if i < 1 then d else if i < 2 then C.inputs else if i < 3 then C.slots else
    cell C (g / C.slots) (g % C.slots) (t % (C.slots+9))

def words (d : ℕ) (C : Net) := (List.range (count d C.slots)).map (entry d C)
def atWord (w : List ℕ) (i : ℕ) := w[i]?.getD 0

def column (q : Query) (i : ℕ) :=
  match q with
  | .field f => col f
  | .source => 7+i

def parse (w : List ℕ) : Net where
  inputs := atWord w 1
  slots := atWord w 2
  get q k p i := atWord w (pos (atWord w 2) k p (column q i))

variable {d k p i u s r : ℕ} {C : Net}

@[simp] theorem word_count (d C) : (words d C).length = count d C.slots := by
  simp [words]

theorem at_entry (h : i < count d C.slots) :
    atWord (words d C) i = entry d C i := by
  simp [atWord,words,List.getElem?_eq_getElem,h]

@[simp] theorem depth (d C) : atWord (words d C) 0 = d := by
  rw [at_entry (by unfold count; omega)]
  rfl

@[simp] theorem inputs (d C) : (parse (words d C)).inputs = C.inputs := by
  change atWord _ _ = _
  rw [at_entry (by unfold count; omega)]
  rfl

@[simp] theorem slots (d C) : (parse (words d C)).slots = C.slots := by
  change atWord _ _ = _
  rw [at_entry (by unfold count; omega)]
  rfl

theorem pos_lt (hk : k ≤ d) (hp : p < s) (hr : r < s+9) :
    pos s k p r < count d s := by
  have v := Nat.mul_le_mul_left s hk
  have t : s*k+p+1 ≤ s*(d+1) := by rw [Nat.mul_succ]; omega
  have b := Nat.mul_le_mul_left (s+9) t
  rw [Nat.mul_succ] at b
  unfold pos count
  omega

theorem at_cell (hk : k ≤ d) (hp : p < C.slots) (hr : r < C.slots+9) :
    atWord (words d C) (pos C.slots k p r) = cell C k p r := by
  rw [at_entry (pos_lt hk hp hr)]
  unfold entry pos
  simp only [Nat.add_sub_cancel_left,Nat.mul_add_div (by omega : 0<C.slots+9),
    Nat.mul_add_div (by omega : 0<C.slots),Nat.div_eq_of_lt hr,Nat.div_eq_of_lt hp,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hr,Nat.add_zero]
  split_ifs <;> first | rfl | omega

theorem col_lt (f : Field) : col f < 7 := by
  cases f with
  | value l r => cases l <;> cases r <;> decide
  | _ => decide

theorem at_field (hk : k ≤ d) (hp : p < C.slots) (f : Field) (j : ℕ) :
    (parse (words d C)).get (.field f) k p j = C.get (.field f) k p 0 := by
  have e : atWord (words d C) 2 = C.slots := slots d C
  have u := col_lt f
  simp only [parse,e,column,at_cell hk hp (by omega : col f < C.slots+9)]
  cases f with
  | value l r => cases l <;> cases r <;> rfl
  | _ => rfl

theorem at_source (hk : k ≤ d) (hp : p < C.slots) (hi : i < C.slots+2) :
    (parse (words d C)).get .source k p i = C.get .source k p i := by
  have e : atWord (words d C) 2 = C.slots := slots d C
  simp only [parse,e,column,at_cell hk hp (by omega : 7+i < C.slots+9)]
  unfold cell
  rw [Nat.add_sub_cancel_left]
  split_ifs <;> first | rfl | omega

theorem fold_eq (op : Logic) (z : Bool) {x y : ℕ → Bool}
    (h : ∀ i < u, x i = y i) : foldBits op z x u = foldBits op z y u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [foldBits,foldBits,ih (fun i hi => h i (by omega)),h u (by omega)]

theorem fire_eq {n} (x : Tape n) (hk : k ≤ d) (p : ℕ) (next : ℕ → Bool) :
    (parse (words d C)).fire x k p next = C.fire x k p next := by
  by_cases hp : p < C.slots
  · let w : ℕ → Bool := fun i => next ((parse (words d C)).get .source k p i)
    let v : ℕ → Bool := fun i => next (C.get .source k p i)
    have z (i : ℕ) (hi : i < C.slots+2) : w i = v i := congrArg next (at_source hk hp hi)
    have eq (op : Logic) (b : Bool) :
        foldBits op b w (min (C.get (.field .arity) k p 0) C.slots) =
        foldBits op b v (min (C.get (.field .arity) k p 0) C.slots) :=
      fold_eq op b (fun i hi => z i (by omega))
    simp only [Net.fire,inputs,slots,at_field hk hp,if_pos hp]
    simp only [w,v] at z eq
    simp only [eq,z 0 (by omega),z 1 (by omega)]
  · simp [Net.fire,hp]

theorem eval_eq {n} (x : Tape n) (hd : k+u ≤ d) (p : ℕ) :
    (parse (words d C)).eval x u k p = C.eval x u k p := by
  induction u generalizing k p with
  | zero => exact fire_eq x (by omega) _ _
  | succ u ih =>
    rw [Net.eval,Net.eval,fire_eq x (by omega)]
    exact congrArg (C.fire x k p) (funext (ih (k:=k+1) (by omega)))

/-- Evaluation uses the header and entries of the finite list alone. -/
def run {n : ℕ} (w : List ℕ) (x : Tape n) : Bool :=
  (parse w).eval x (atWord w 0) 0 0

@[simp] theorem run_words {n} (x : Tape n) (d C) : run (words d C) x = C.eval x d 0 0 := by
  rw [run,depth,eval_eq x (by omega)]

end
end FirstBatch.VI.Serial
