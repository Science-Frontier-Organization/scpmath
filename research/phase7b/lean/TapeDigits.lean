import TapeMachine

namespace Phase7B.TapeMachine
open Phase6B.Shift

variable {w : Nat}

def digit (x H : Nat) : Bool := decide (x/H%2=1)
def replaceBit (x H : Nat) (b : Bool) := x+b.toNat*H-(digit x H).toNat*H
def adjust (R H : Nat) : Motion → Nat
  | .stay => H
  | .left => if H=1 then 1 else H/2
  | .right => if 2*H=R then H else 2*H

theorem digit_test (x i : Nat) : digit x (2^i) = x.testBit i := by
  induction i generalizing x with
  | zero => simp [digit,Nat.testBit_zero]
  | succ i ih =>
    rw [Nat.testBit_succ,←ih,digit,digit,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 2]

def rest (u : Bits (w+1)) : Bits w := fun i => u i.succ

theorem expand (u : Bits (w+1)) :
    addressOf u=(u 0).toNat + 2*addressOf (rest u) := by
  unfold addressOf
  rw [List.finRange_succ,List.foldr_cons,List.foldr_map]
  rfl

theorem small_bit (b : Bool) : b.toNat<2 := by cases b <;> decide

theorem addr_lt (u : Bits w) : addressOf u < 2^w := by
  induction w with
  | zero => exact Nat.succ_pos 0
  | succ w ih =>
    rw [expand,Nat.pow_succ]
    have a := ih (rest u)
    have b := small_bit (u 0)
    omega

theorem digit_correct (u : Bits w) (i : Fin w) :
    digit (addressOf u) (2^i.val) = u i := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    cases i using Fin.cases with
    | zero =>
      rw [expand,digit,Fin.val_zero,Nat.pow_zero,Nat.div_one,Nat.add_comm,
        Nat.mul_add_mod,Nat.mod_eq_of_lt (small_bit _)]
      cases u 0 <;> rfl
    | succ i =>
      rw [expand,digit,Fin.val_succ,Nat.pow_succ,Nat.mul_comm _ 2,
        ←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (small_bit _),Nat.zero_add]
      exact ih (rest u) i

theorem write_sum (u : Bits w) (i : Fin w) (b : Bool) :
    addressOf (write u i b)+(u i).toNat*2^i.val = addressOf u + b.toNat*2^i.val := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    rw [expand,expand u]
    cases i using Fin.cases with
    | zero =>
      have e : rest (write u 0 b)=rest u := by funext j; simp [rest,write,Fin.ext_iff]
      rw [e]
      simp [write]
      omega
    | succ i =>
      have e : rest (write u i.succ b)=write (rest u) i b := by
        funext j
        simp [rest,write]
      have a := ih (rest u) i
      have f : write u i.succ b 0=u 0 := by simp [write,Fin.ext_iff]
      have g : rest u i=u i.succ := rfl
      rw [g] at a
      rw [f,e,Fin.val_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
      omega

theorem write_ok (u : Bits w) (i : Fin w) (b : Bool) :
    replaceBit (addressOf u) (2^i.val) b = addressOf (write u i b) := by
  rw [replaceBit,digit_correct,←write_sum,Nat.add_sub_cancel]

theorem move_ok (i : Fin w) (d : Motion) :
    adjust (2^w) (2^i.val) d = 2^(headStep i d).val := by
  cases d with
  | stay => rfl
  | left =>
    by_cases h : i.val=0
    · simp [adjust,headStep,h]
    · have hi : 1≤i.val := by omega
      have t := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (show 0<i.val by omega)
      rw [Nat.pow_zero] at t
      rw [adjust,if_neg (Nat.ne_of_gt t)]
      exact Nat.pow_div (n:=1) hi (by decide)
  | right =>
    rw [adjust, Nat.mul_comm,←Nat.pow_succ]
    by_cases h : i.val+1=w
    · rw [if_pos (congrArg (fun j => (2:Nat)^j) h)]
      apply congrArg (fun j => 2^j)
      simp only [headStep]
      omega
    · have u : i.val+1<w := by omega
      have v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr u
      simp only [if_neg (Nat.ne_of_lt v),headStep,Nat.min_eq_left (by omega : i.val+1≤w-1)]

#print axioms write_ok
#print axioms move_ok
end Phase7B.TapeMachine
