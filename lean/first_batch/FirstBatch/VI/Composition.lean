import FirstBatch.VI.Roots

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section


/-! A two-stage deterministic length machine. An even state runs the
first loop. In an odd state the first result stays in a low register,
while the high register runs the second loop on a computed argument. -/

namespace Compose

def radix (d n : ℕ) := (n+2)^d + 1

def before (s : ℕ) := 2*s
def after (d n v j : ℕ) := 2*(radix d n * j + v)+1
def value (d n k : ℕ) := k/2 % radix d n
def high (d n k : ℕ) := k/2 / radix d n

variable {U W : ℕ → ℕ → ℕ}

theorem radix_term (d : ℕ) : Length (radix d) :=
  ((len.add (Num.k 2)).pow d).add (Num.k 1)

theorem visit {e : Env → ℕ} (a : Num e) (d : ℕ) :
    Num (fun r => radix d (e r)) :=
  ((a.add (Num.k 2)).pow d).add (Num.k 1)

theorem low_term (d : ℕ) : Binary (value d) :=
  fun a b => (b.div (Num.k 2)).mod (visit a d)

theorem high_term (d : ℕ) : Binary (high d) :=
  fun a b => (b.div (Num.k 2)).div (visit a d)

theorem encode {n v j : Env → ℕ} (d : ℕ) (a : Num n) (b : Num v) (c : Num j) :
    Num (fun r => after d (n r) (v r) (j r)) :=
  ((Num.k 2).mul (((visit a d).mul c).add b)).add (Num.k 1)

def both (A B : Loop) (arg : Binary U) (out : Binary W) (d e : ℕ) : Loop where
  exponent := e
  test n k :=
    if k % 2 = 0 then 1 else B.test (U n (value d n k)) (high d n k)
  move n k :=
    if k % 2 = 0 then
      if A.test n (k/2) = 0 then after d n (A.out n (k/2)) 0
      else before (A.move n (k/2))
    else after d n (value d n k) (B.move (U n (value d n k)) (high d n k))
  out n k := W (value d n k) (B.out (U n (value d n k)) (high d n k))
  test_term := fun a b =>
    ((b.mod (Num.k 2)).eq (Num.k 0)).pick (Num.k 1)
      (B.test_term (arg a (low_term d a b)) (high_term d a b))
  move_term := fun a b =>
    ((b.mod (Num.k 2)).eq (Num.k 0)).pick
      (((A.test_term a (b.div (Num.k 2))).eq (Num.k 0)).pick
        (encode d a (A.out_term a (b.div (Num.k 2))) (Num.k 0))
        ((Num.k 2).mul (A.move_term a (b.div (Num.k 2)))))
      (encode d a (low_term d a b)
        (B.move_term (arg a (low_term d a b)) (high_term d a b)))
  out_term := fun a b =>
    out (low_term d a b) (B.out_term (arg a (low_term d a b)) (high_term d a b))

variable {d e n v j : ℕ}

theorem decode (hv : v < radix d n) :
    value d n (after d n v j) = v ∧ high d n (after d n v j) = j := by
  have q : after d n v j / 2 = radix d n * j + v := by unfold after; omega
  simp only [value,high,q,Nat.mul_add_mod,Nat.mod_eq_of_lt hv,
    Nat.mul_add_div (Nat.zero_lt_of_lt hv),Nat.div_eq_of_lt hv,add_zero,and_self]

variable {A B : Loop} (arg : Binary U) (out : Binary W)

theorem second (hv : v < radix d n)
    (room : after d n v (B.space (U n v)) ≤ (n+2)^e)
    {m : ℕ} (r : B.Run (U n v) j m) :
    (both A B arg out d e).Run n (after d n v j) (W v m) := by
  have fits (s : ℕ) (hs : s < B.space (U n v)) :
      after d n v s < (both A B arg out d e).space n := by
    apply Nat.lt_of_lt_of_le _ room
    have := Nat.mul_lt_mul_of_pos_left hs (Nat.zero_lt_of_lt hv)
    unfold after
    omega
  have odd (s : ℕ) : after d n v s % 2 ≠ 0 := by unfold after; omega
  induction r with
  | @stop s hs ht =>
    have a := decode (j:=s) hv
    have eq : W v (B.out (U n v) s) = (both A B arg out d e).out n (after d n v s) := by
      simp only [both,a.1,a.2]
    rw [eq]
    apply Loop.Run.stop (fits s hs)
    simp only [both,if_neg (odd s),a.1,a.2,ht]
  | @step s m hs ht _ ih =>
    have a := decode (j:=s) hv
    apply Loop.Run.step (fits s hs)
    · simpa only [both,if_neg (odd s),a.1,a.2] using ht
    · simpa only [both,if_neg (odd s),a.1,a.2] using ih

theorem first (room : before (A.space n) ≤ (n+2)^e)
    {s m} (r : A.Run n s v) (r' : (both A B arg out d e).Run n (after d n v 0) m) :
    (both A B arg out d e).Run n (before s) m := by
  have fits (s : ℕ) (hs : s < A.space n) : before s < (both A B arg out d e).space n :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 2)) room
  induction r with
  | @stop s hs ht =>
    apply Loop.Run.step (fits s hs)
    · simp [both,before]
    · simpa [both,before,ht] using r'
  | @step s _ hs ht _ ih =>
    apply Loop.Run.step (fits s hs)
    · simp [both,before]
    · simpa [both,before,ht] using ih r'
end Compose
end
end FirstBatch.VI
