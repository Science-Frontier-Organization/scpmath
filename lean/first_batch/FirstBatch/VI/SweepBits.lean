import TapeDigits
import Mathlib.Data.Nat.Basic

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.TapeMachine
open Phase6B.Shift

/-! Ripple carry, borrow and zero testing on the low-endian tape. -/

def bin (w a : ℕ) : Bits w := fun i => a.testBit i.val
def emptyLow (a j : ℕ) : Bool := decide (a % 2^j = 0)

theorem binary {a w : ℕ} (h : a < 2^w) : addressOf (bin w a) = a := by
  induction w generalizing a with
  | zero => have z : a = 0 := by rw [Nat.pow_zero] at h; omega
            subst a
            rfl
  | succ w ih =>
    rw [expand]
    have b : rest (bin (w+1) a) = bin w (a/2) := by
      funext i
      exact Nat.testBit_succ _ _
    rw [b,ih (by rw [Nat.pow_succ] at h; omega)]
    change (a.testBit 0).toNat + _ = a
    rw [Nat.testBit_zero]
    have z : (decide (a % 2 = 1)).toNat = a % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with e|e <;> rw [e] <;> decide
    rw [z,Nat.mod_add_div]

theorem emptyLow_zero (a : ℕ) : emptyLow a 0 = true := by simp [emptyLow,Nat.mod_one]

theorem emptyLow_step (a j : ℕ) :
    emptyLow a (j+1) = (emptyLow a j && !a.testBit j) := by
  rw [emptyLow,Nat.pow_succ,Nat.mod_mul,emptyLow,Nat.testBit_to_div_mod]
  by_cases h : a / 2^j % 2 = 1
  · rw [h,Nat.mul_one]
    have := Nat.two_pow_pos j
    simp [show a%2^j+2^j ≠ 0 by omega]
  · rw [show a / 2^j % 2 = 0 by omega,Nat.mul_zero,Nat.add_zero]
    simp

theorem add_digit (a j : ℕ) :
    (a+1).testBit j = if emptyLow (a+1) j then !(a.testBit j) else a.testBit j := by
  rw [Nat.testBit_to_div_mod,Nat.testBit_to_div_mod]
  by_cases h : (a+1) % 2^j = 0
  · rw [Nat.succ_div_of_mod_eq_zero h]
    simp only [emptyLow,h,decide_true,if_true]
    by_cases t : a/2^j % 2 = 1
    · simp [t,show (a/2^j+1)%2 = 0 by omega]
    · simp [t,show (a/2^j+1)%2 = 1 by omega]
  · rw [Nat.succ_div_of_mod_ne_zero h]
    simp [emptyLow,h]

theorem sub_digit {a : ℕ} (h : 0 < a) (j : ℕ) :
    (a-1).testBit j = if emptyLow a j then !(a.testBit j) else a.testBit j := by
  have e := add_digit (a-1) j
  rw [Nat.sub_add_cancel h] at e
  cases z : emptyLow a j <;> simp [z] at e ⊢ <;> simp [e]

theorem carry (a j : ℕ) :
    emptyLow (a+1) (j+1) = (emptyLow (a+1) j && a.testBit j) := by
  rw [emptyLow_step,add_digit]
  cases emptyLow (a+1) j <;> simp

theorem zero_test {a j : ℕ} (h : a < 2^j) :
    emptyLow a j = decide (a = 0) := by rw [emptyLow,Nat.mod_eq_of_lt h]

theorem overflow {a j : ℕ} (h : a < 2^j) :
    emptyLow (a+1) j = decide (2^j ≤ a+1) := by
  by_cases hi : a+1 < 2^j
  · simp [zero_test hi,hi]
  · simp [emptyLow,show a+1 = 2^j by omega]

inductive Op
  | test
  | add
  | sub

def Op.tick : Op → Bool → Bool → Bool × Bool
  | .test, f, b => (f && !b,b)
  | .add, f, b => (f && b,if f then !b else b)
  | .sub, f, b => (f && !b,if f then !b else b)

def Op.out : Op → ℕ → ℕ
  | .test, a => a
  | .add, a => a+1
  | .sub, a => a-1

def Op.flag (o : Op) (a j : ℕ) :=
  match o with
  | .add => emptyLow (a+1) j
  | _ => emptyLow a j

theorem Op.start (o : Op) (a) : o.flag a 0 = true := by cases o <;> simp [flag,emptyLow_zero]

theorem Op.law (o : Op) (a j) (ok : o = .sub → 0 < a) :
    o.tick (o.flag a j) (a.testBit j) = (o.flag a (j+1),(o.out a).testBit j) := by
  cases o with
  | test => simp [tick,out,flag,emptyLow_step]
  | add => simp [tick,out,flag,carry,add_digit]
  | sub => simp [tick,out,flag,emptyLow_step,sub_digit (ok rfl)]

#print axioms Op.law
end FirstBatch.VI.Sweep
