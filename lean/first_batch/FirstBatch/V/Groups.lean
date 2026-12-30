import FirstBatch.V.Comparison
import Mathlib.Data.Complex.ExponentialBounds

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
def confidenceLog (δ : ℝ) := log (1/δ)
def groupIndex (δ : ℝ) := ⌈(8*confidenceLog δ-1)/2⌉₊
def groups (δ : ℝ) := 2*groupIndex δ + 1
def allowance (B δ : ℝ) := (↑⌊B / groups δ⌋₊ : ℝ)

variable {δ B : ℝ}

theorem log_min (hd : 0 < δ) (hd' : δ ≤ 1/10) : 2 ≤ confidenceLog δ := by
  have p : 10 ≤ 1/δ := (le_div_iff₀ hd).mpr (by linarith)
  unfold confidenceLog
  rw [Real.le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ p
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_lt_d9,exp_pos 1]

theorem groups_pos (δ : ℝ) : 0 < (groups δ:ℝ) := by unfold groups; positivity

theorem groups_lower (δ : ℝ) : 8*confidenceLog δ ≤ (groups δ:ℝ) := by
  unfold groups groupIndex
  push_cast
  linarith [Nat.le_ceil ((8*confidenceLog δ-1)/2)]

theorem groups_smallest (δ : ℝ) (k : ℕ) (h : 8*confidenceLog δ ≤ (↑(2*k+1:ℕ):ℝ)) :
    groups δ ≤ 2*k+1 := by
  push_cast at h
  have q : groupIndex δ ≤ k := Nat.ceil_le.mpr (by linarith)
  unfold groups
  omega

theorem groups_upper (p : 2 ≤ confidenceLog δ) :
    (groups δ:ℝ) ≤ 8*confidenceLog δ + 2 ∧ (groups δ:ℝ) ≤ 9*confidenceLog δ := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ (8*confidenceLog δ-1)/2 by linarith)
  unfold groups groupIndex
  push_cast
  constructor <;> linarith

theorem allowance_budget (h : 0 ≤ B) (δ : ℝ) :
    (groups δ:ℝ)*allowance B δ ≤ B := by
  have g := groups_pos δ
  rw [mul_comm,← le_div_iff₀ g]
  exact Nat.floor_le (by positivity)

theorem group_small (p : 2 ≤ confidenceLog δ) (h : B < 4 * (groups δ:ℝ)) :
    B/confidenceLog δ ≤ 6^2 := by
  rw [div_le_iff₀ (show 0 < confidenceLog δ by linarith)]
  linarith [(groups_upper p).2]

theorem group_large (p : 2 ≤ confidenceLog δ) (h : 4 * (groups δ:ℝ) ≤ B) :
    4 ≤ allowance B δ ∧ B/confidenceLog δ ≤ 18 * allowance B δ := by
  have g := groups_pos δ
  have lo : 4 ≤ B/groups δ := (le_div_iff₀ g).mpr h
  have q : (4:ℕ) ≤ ⌊B/groups δ⌋₊ := Nat.le_floor (by norm_num; exact lo)
  have a : 4 ≤ allowance B δ := by unfold allowance; exact_mod_cast q
  have w : B/groups δ < allowance B δ+1 := Nat.lt_floor_add_one _
  have r : B ≤ 2 * allowance B δ * groups δ := (div_le_iff₀ g).mp (by linarith)
  refine ⟨a, (div_le_iff₀ (show 0 < confidenceLog δ by linarith)).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_left (groups_upper p).2 (show 0 ≤ allowance B δ by linarith)]

theorem groups_rate (F : Measure ℕ) [IsProbabilityMeasure F] (p : 2 ≤ confidenceLog δ)
    (hb : 0 < B) (h : 4 * (groups δ:ℝ) ≤ B) :
    rate (allowance B δ) F ≤ 5 * rate (B/confidenceLog δ) F := by
  have q := group_large p h
  exact rate_compare F (by linarith [q.1])
    (div_pos hb (by linarith)) (by norm_num) (by linarith)

end
end FirstBatch.V
