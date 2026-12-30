import FirstBatch.VI.SweepPass
import Mathlib.Data.Nat.Basic

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! A bit of each of J+1 counters appears in every consecutive
block of J+1 work cells. The other track is the actual (contiguous)
input-address register. Only the phase modulo J+1 is kept in the control. -/
open Counter
variable {J L i n : ℕ}

abbrev Aux (J : ℕ) := Fin (J+1) × Bool

def phase (J j : ℕ) : Fin (J+1) := ⟨j%(J+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def nextPhase (k : Fin (J+1)) := phase J (k.val+1)
theorem next_phase (J j : ℕ) : nextPhase (phase J j) = phase J (j+1) :=
  Fin.ext (Nat.mod_add_mod ..)

theorem first_phase (J : ℕ) : phase J 0 = 0 := Fin.ext (Nat.zero_mod _)
theorem last_phase (J L : ℕ) : phase J ((J+1)*L) = 0 := Fin.ext (Nat.mul_mod_right ..)

def past (J i j : ℕ) := j/(J+1) + (if i < j%(J+1) then 1 else 0)

theorem past_zero (J i : ℕ) : past J i 0 = 0 := by simp [past]
theorem past_end (J i L : ℕ) : past J i ((J+1)*L) = L := by
  unfold past
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _),Nat.mul_mod_right,if_neg (Nat.not_lt_zero _),
    Nat.add_zero]

theorem past_target {j : ℕ} (h : j%(J+1)=i) : past J i j = j/(J+1) := by simp [past,h]

theorem past_step (hi : i ≤ J) (j : ℕ) :
    past J i (j+1) = past J i j + (if j%(J+1)=i then 1 else 0) := by
  have hi' : j % (J+1) < J+1 := Nat.mod_lt _ (Nat.succ_pos _)
  have eq := Nat.mod_add_mod j (J+1) 1
  unfold past
  by_cases z : j%(J+1)+1 = J+1
  · rw [z,Nat.mod_self] at eq
    rw [Nat.succ_div_of_mod_eq_zero eq.symm,←eq]
    split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (by omega : j%(J+1)+1 < J+1)] at eq
    rw [Nat.succ_div_of_mod_ne_zero (by omega : (j+1)%(J+1) ≠ 0),←eq]
    split_ifs <;> omega

def weave (J L : ℕ) (r : R) : Bits ((J+1)*L) :=
  fun j => (r (j.val%(J+1))).testBit (j.val/(J+1))

theorem weave_blank (J L : ℕ) : weave J L (fun _ => 0) = fun _ => false := by
  funext j
  exact Nat.testBit_lt_two_pow (Nat.two_pow_pos _)

#print axioms past_step
end FirstBatch.VI.Sweep
