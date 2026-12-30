import FirstBatch.II.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The floor bounds (1) and the leading constant one. -/

namespace FirstBatch.II
open Filter Topology

theorem pow_le_rpow_iff {m n p q : ℕ} (hq : 0 < q) :
    (m : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) / q) ↔ m^q ≤ n^p := by
  rw [div_eq_mul_inv, Real.rpow_natCast_mul (Nat.cast_nonneg n),
    Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg m) (by positivity)
      (Nat.cast_pos.mpr hq), Real.rpow_natCast]
  exact_mod_cast Iff.rfl

namespace Pair

variable {A : Pattern} {p q : ℕ}

theorem root_lower (h : Pair A p q) {n : ℕ} (hn : 0 < n) :
    ⌊(n : ℝ) ^ (1 / (q : ℝ))⌋₊ ^ p ≤ A.k n := by
  have hq := h.positive.trans_le h.ordered
  have hroot : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (q : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  apply h.lower (Nat.floor_pos.mpr hroot)
  have e := (pow_le_rpow_iff (p := 1) (n := n) hq
    (m := ⌊(n : ℝ) ^ (1 / (q : ℝ))⌋₊))
  simp only [Nat.cast_one,pow_one] at e
  exact e.mp (Nat.floor_le (by positivity))

theorem real_upper (h : Pair A p q) {n : ℕ} (hn : 0 < n) :
    (A.k n : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) / q) :=
  (pow_le_rpow_iff (h.positive.trans_le h.ordered)).mpr (h.k_upper hn)

/-- Equation (1) with both bounds rounded in the integers. -/
theorem floor_bounds (h : Pair A p q) {n : ℕ} (hn : 0 < n) :
    ⌊(n : ℝ) ^ (1 / (q : ℝ))⌋₊ ^ p ≤ A.k n ∧
      A.k n ≤ ⌊(n : ℝ) ^ ((p : ℝ) / q)⌋₊ :=
  ⟨h.root_lower hn, Nat.le_floor (h.real_upper hn)⟩

theorem ratio (h : Pair A p q) :
    Tendsto (fun n : ℕ => (A.k n : ℝ) / (n : ℝ) ^ ((p : ℝ) / q)) atTop (𝓝 1) := by
  have hq := h.positive.trans_le h.ordered
  let root := fun n : ℕ => (n : ℝ) ^ (1 / (q : ℝ))
  have hl : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (q : ℝ))).comp
      tendsto_natCast_atTop_atTop
  have low : Tendsto (fun n : ℕ => ((⌊root n⌋₊ : ℝ) / root n) ^ p) atTop (𝓝 1) := by
    simpa only [Function.comp_def,one_pow] using
      ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hl).pow p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have he : (root n)^p = (n : ℝ)^((p : ℝ) / q) := by
      unfold root
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),one_div,mul_comm,div_eq_mul_inv]
    rw [div_pow,he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h.root_lower hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_one (by positivity)).mpr (h.real_upper hn)

end Pair
end FirstBatch.II
