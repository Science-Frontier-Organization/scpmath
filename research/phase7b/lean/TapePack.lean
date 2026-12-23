import TapeDigits

namespace Phase7B.TapeMachine
open Phase6B.Shift

deriving instance DecidableEq for View

structure Raw where
  ctrl : Nat
  head : Nat
  work : Nat
  addr : Nat

namespace Raw
def pack (r : Raw) (R : Nat) := 3+(R*(R*(R*r.ctrl+r.head)+r.work)+r.addr)
def unpack (R j : Nat) : Raw :=
  let a := j-3
  ⟨a/R/R/R, a/R/R%R, a/R%R, a%R⟩

theorem back (r : Raw) (R : Nat) (h : r.head<R) (w : r.work<R) (a : r.addr<R) :
    unpack R (r.pack R)=r := by
  have p := Nat.lt_of_le_of_lt (Nat.zero_le _) a
  simp only [unpack,pack,Nat.add_sub_cancel_left,Nat.mul_add_div p,Nat.div_eq_of_lt a,
    Nat.add_zero,Nat.div_eq_of_lt w,Nat.div_eq_of_lt h,Nat.mul_add_mod,
    Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt w,Nat.mod_eq_of_lt h]

def see (r : Raw) (R n : Nat) : View :=
  ⟨digit r.work r.head,digit r.addr r.head,digit n r.head,
   decide (r.head=1),decide (2*r.head=R)⟩

def step {c : Nat} (r : Raw) (R : Nat) (t : Rule c) : Raw :=
  ⟨t.dest.val,adjust R r.head t.move,
    replaceBit r.work r.head t.writeWork,replaceBit r.addr r.head t.writeAddress⟩
end Raw

namespace Machine
variable (A : Machine) (n : Nat)

def radix := 2^(A.W n)
def raw (q : A.Config n) : Raw :=
  ⟨q.1.val,2^q.2.1.val,addressOf q.2.2.1,addressOf q.2.2.2⟩

def finalCodes := A.accepting.map Fin.val
def enc (r : Raw) := if r.ctrl∈A.finalCodes then 1 else r.pack (A.radix n)
def code (q : A.Config n) := A.enc n (A.raw n q)
def bound := 4+(A.radix n*(A.radix n*(A.radix n*A.controls+A.radix n)+A.radix n)+A.radix n)

theorem radix_good : 0<A.radix n := Nat.two_pow_pos _
theorem radix_expr : A.radix n=(2^(n+2).log2*2)^(A.multiplier+1) := by
  unfold radix W span
  rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_succ 2 (Nat.log2 (n+2))]
theorem bound_poly : Poly A.bound := by
  have r : Poly A.radix := bit_poly _
  have w := (r.mul (Poly.konst A.controls)).add r
  exact (Poly.konst 4).add ((r.mul ((r.mul w).add r)).add r)

theorem raw_fit (q : A.Config n) :
    (A.raw n q).head<A.radix n ∧ (A.raw n q).work<A.radix n ∧ (A.raw n q).addr<A.radix n :=
  ⟨(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr q.2.1.isLt,addr_lt _,addr_lt _⟩

theorem code_fit (q : A.Config n) : A.code n q < A.bound n := by
  obtain ⟨a,b,c⟩ := A.raw_fit n q
  have u : (A.raw n q).ctrl≤A.controls := Nat.le_of_lt_succ q.1.isLt
  have h := Nat.add_le_add (Nat.mul_le_mul_left (A.radix n) u) (Nat.le_of_lt a)
  have w := Nat.add_le_add (Nat.mul_le_mul_left (A.radix n) h) (Nat.le_of_lt b)
  have j := Nat.add_le_add (Nat.mul_le_mul_left (A.radix n) w) (Nat.le_of_lt c)
  unfold code enc Raw.pack bound
  split <;> omega

theorem marked (q : A.Config n) : (A.raw n q).ctrl∈A.finalCodes ↔ A.accepts n q := by
  simp only [finalCodes,raw,List.mem_map,←Fin.ext_iff,accepts,exists_eq_right]

theorem code_one (q : A.Config n) : A.code n q=1 ↔ A.accepts n q := by
  unfold code enc
  rw [←A.marked]
  split <;> simp_all [Raw.pack] <;> omega

theorem code_live (q : A.Config n) (h : ¬A.accepts n q) :
    3 ≤ A.code n q ∧ Raw.unpack (A.radix n) (A.code n q)=A.raw n q := by
  obtain ⟨a,b,c⟩ := A.raw_fit n q
  rw [code,enc,if_neg (mt (A.marked n q).mp h)]
  exact ⟨Nat.le_add_right ..,Raw.back _ _ a b c⟩

theorem raw_view (q : A.Config n) :
    (A.raw n q).see (A.radix n) n = A.view n q := by
  have z : (2:Nat)^q.2.1.val=1 ↔ q.2.1.val=0 := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro ne
      have k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (Nat.pos_of_ne_zero ne)
      rw [Nat.pow_zero,h] at k
      exact Nat.lt_irrefl _ k
    · intro h; rw [h,Nat.pow_zero]
  have r : (2:Nat)*2^q.2.1.val=A.radix n ↔ q.2.1.val+1=A.W n := by
    rw [Nat.mul_comm,←Nat.pow_succ,radix]
    constructor
    · intro h
      apply Nat.le_antisymm
      · apply Nat.le_of_not_gt
        intro e
        exact (Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr e)) h.symm
      · apply Nat.le_of_not_gt
        intro e
        exact (Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr e)) h
    · intro e; exact congrArg (fun x => 2^x) e
  simp only [raw,Raw.see,view,digit_correct,digit_test n,z,r]

theorem raw_step (q : A.Config n) (t : Rule A.controls) :
    (A.raw n q).step (A.radix n) t=A.raw n (A.applyRule n q t) := by
  simp only [raw,Raw.step,applyRule,radix,move_ok,write_ok]

#print axioms raw_view
#print axioms raw_step
end Machine
end Phase7B.TapeMachine
