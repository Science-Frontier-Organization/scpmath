import FirstBatch.VI.FootprintEncoding
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Definition 3.1 and Proposition 3.5. The space constant and state count

All estimates hold at n=0. The polynomial bound on the number of states
is derived from the bit count, with one additional sink.
-/

namespace FirstBatch.VI.Footprint
open Phase7B Phase7B.TapeMachine Phase6B.Shift
open Phase6B.Segments Phase6B.Eight

variable {m n w : ℕ}

open Real

theorem log_bounds (n : ℕ) :
    1 ≤ logb 2 ((n:ℝ)+2) ∧ ((n+2).log2 : ℝ) ≤ logb 2 ((n:ℝ)+2) := by
  have e : (n+2).log2 = ⌊logb 2 ((n:ℝ)+2)⌋₊ := by
    rw [Nat.log2_eq_log_two]
    simpa using (natFloor_logb_natCast 2 (n+2)).symm
  have p : 1 ≤ logb 2 ((n:ℝ)+2) :=
    (logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.trans_le
      (logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  rw [e]
  exact ⟨p,Nat.floor_le (zero_le_one.trans p)⟩

/-- A count of c·log₂(n+2) bits allows at most (n+2)^c strings. -/
theorem pow_bound {c : ℕ} (h : (w:ℝ) ≤ c * logb 2 ((n:ℝ)+2)) :
    2 ^ w ≤ (n+2)^c := by
  have le : (2:ℝ)^w ≤ ((n:ℝ)+2)^c := by
    apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [logb_pow,logb_pow,logb_self_eq_one (by norm_num),mul_one]
    exact h
  exact_mod_cast le

variable (A : Machine) (n : ℕ)

def coefficient := controlBits A + 6*(A.multiplier+1)

theorem head_bound : headBits A n ≤ A.W n :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp Nat.lt_two_pow_self.le

theorem track_bound :
    (A.W n : ℝ) ≤ 2 * (A.multiplier+1:ℝ) * logb 2 ((n:ℝ)+2) := by
  obtain ⟨hp,hq⟩ := log_bounds n
  have ht := mul_le_mul_of_nonneg_left (add_le_add hq hp)
    (show (0:ℝ) ≤ A.multiplier + 1 by positivity)
  change (((A.multiplier+1)*((n+2).log2+1) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  linarith only [ht]

theorem bits_bound :
    (bits A n : ℝ) ≤ coefficient A * logb 2 ((n:ℝ)+2) := by
  have ctrl := mul_le_mul_of_nonneg_left (log_bounds n).1
    (Nat.cast_nonneg (α:=ℝ) (controlBits A))
  have head : (headBits A n : ℝ) ≤ A.W n := by exact_mod_cast head_bound A n
  unfold coefficient bits
  push_cast
  linarith only [ctrl,head,track_bound A n]

theorem exact_count :
    Fintype.card (A.Config n) = (A.controls+1) * (A.W n * (2^(A.W n) * 2^(A.W n))) := by
  simp [Machine.Config,Bits,Fintype.card_fun,Fintype.card_prod]

theorem config_limit :
    Fintype.card (A.Config n) ≤ 2^(bits A n) ∧
    2^(bits A n) ≤ (n+2)^(coefficient A) := by
  refine ⟨?_,pow_bound (bits_bound A n)⟩
  simpa only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    using Fintype.card_le_of_injective _ (encode_injective A n)

theorem graph_limit :
    Fintype.card (Option (A.Config n)) ≤ (n+2)^(coefficient A+1) := by
  rw [Fintype.card_option,Nat.pow_succ]
  obtain ⟨h₁,h₂⟩ := config_limit A n
  have hp : 0 < (n+2)^(coefficient A) := Nat.pow_pos (by omega)
  calc
    _ ≤ (n+2)^(coefficient A) * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem configuration_space :
    ∃ c : ℕ, ∀ N : ℕ, ∃ (w : ℕ) (e : A.Config N ↪ Bits w)
      (d : Bits w → Option (A.Config N)),
      w = Nat.clog 2 (A.controls+1) + (Nat.clog 2 (A.W N) + (A.W N + A.W N)) ∧
      (w:ℝ) ≤ c * logb 2 ((N:ℝ)+2) ∧
      ∀ u q, d u = some q ↔ e q = u :=
  ⟨coefficient A,fun N => ⟨bits A N,embedding A N,decode A N,rfl,
    bits_bound A N,decode_iff A N⟩⟩

end FirstBatch.VI.Footprint
