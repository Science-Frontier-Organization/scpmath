import FirstBatch.VI.HaltShort

/-!
# A logarithmic-space countdown

Zero is the initial control and 1,2 the accepting/rejecting controls. Otherwise
a data control contains (fuel, old control) in radix P.cap n. Decoding remains
total for every value of the new control, including unreachable ones.
-/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P : Program} {q m s : ℕ}

def store (P : Program) (n m q : ℕ) : ℕ :=
  if q = 1 then 1 else if q = 2 then 2 else P.cap n*m + q + 3

def remaining (P : Program) (n s : ℕ) : ℕ :=
  if s = 0 then P.cap n else (s-3) / P.cap n

def origin (P : Program) (n s : ℕ) : ℕ :=
  if s = 0 then 0 else (s-3) % P.cap n

def destination (P : Program) (n m q : ℕ) : ℕ :=
  if q < P.cap n then store P n (m-1) q else 2

structure Linked (P : Program) (n s m q : ℕ) : Prop where
  small : q < P.cap n
  yes : s = 1 ↔ q = 1
  no : s = 2 ↔ q = 2
  data : live q → remaining P n s = m ∧ origin P n s = q

lemma Linked.active (h : Linked P n s m q) : live s ↔ live q :=
  and_congr (not_congr h.yes) (not_congr h.no)

lemma start (P : Program) (n : ℕ) : Linked P n 0 (P.cap n) 0 := by
  exact ⟨Nat.lt_trans (by decide) (P.room n),Iff.rfl,Iff.rfl,fun _ => ⟨rfl,rfl⟩⟩

lemma linked (h : q < P.cap n) (m : ℕ) : Linked P n (store P n m q) m q := by
  refine ⟨h,?_,?_,?_⟩
  · unfold store
    split
    · omega
    split <;> omega
  · unfold store
    split
    · omega
    split <;> omega
  · rintro ⟨h1,h2⟩
    have hp := Nat.zero_lt_of_lt h
    simp only [store, if_neg h1, if_neg h2, remaining, origin, Nat.add_sub_cancel]
    simp [Nat.mul_add_div hp,Nat.div_eq_of_lt h,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

def bound (P : Program) (n : ℕ) : ℕ := P.cap n * P.cap n + P.cap n + 4

lemma store_lt (h : q < P.cap n) (hm : m ≤ P.cap n) : store P n m q < bound P n := by
  have := Nat.mul_le_mul_left (P.cap n) hm
  unfold store bound
  split
  · omega
  split <;> omega

lemma cap_poly (P : Program) : Poly P.cap := Poly.pow (P.power+2)

lemma bound_poly (P : Program) : Poly (bound P) :=
  (((cap_poly P).mul (cap_poly P)).add (cap_poly P)).add (Poly.konst 4)

lemma remaining_bound (P : Program) (n s : ℕ) : remaining P n s ≤ P.cap n + s := by
  have := Nat.div_le_self (s-3) (P.cap n)
  unfold remaining
  split <;> omega

def shadow (P : Program) (e : Env) : Env :=
  {e with here := origin P e.length e.here}

def send (P : Program) (e : Env) (b : Bool) : ℕ :=
  if remaining P e.length e.here = 0 then 2
  else destination P e.length (remaining P e.length e.here)
    ((if b then P.yes else P.no).eval (shadow P e))

lemma num_remaining (P : Program) : Num (fun e => remaining P e.length e.here) :=
  (state.eq (Num.k 0)).pick (Num.cap P len) ((state.sub (Num.k 3)).div (Num.cap P len))

lemma well_shadow (P : Program) : Well (shadow P) :=
  ⟨len,(state.eq (Num.k 0)).pick (Num.k 0)
    ((state.sub (Num.k 3)).mod (Num.cap P len)),guess,normal.2.2.2⟩

lemma num_destination (P : Program) {f : Env → ℕ} (u : Num f) :
    Num (fun e => destination P e.length (remaining P e.length e.here) (f e)) := by
  have c := Num.cap P len
  have a := ((c.mul ((num_remaining P).sub (Num.k 1))).add u).add (Num.k 3)
  exact (u.lt c).pick ((u.eq (Num.k 1)).pick (Num.k 1)
    ((u.eq (Num.k 2)).pick (Num.k 2) a)) (Num.k 2)

lemma num_send (P : Program) (b : Bool) : Num (fun e => send P e b) :=
  ((num_remaining P).eq (Num.k 0)).pick (Num.k 2) (num_destination P
    ((well_shadow P).eval (if b then P.yes else P.no)))

end FirstBatch.VI.Halt
