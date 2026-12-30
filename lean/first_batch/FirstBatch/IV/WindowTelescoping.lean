import FirstBatch.IV.WindowSplits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The partition j = ⌊T^(1/3)⌋ in Section 4.1

The normalized sum of all j−1 defects tends to zero at every fixed
finite Lᵖ exponent p ≥ 1. No independence of those defects is required.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace FirstBatch.IV.Poisson.Splits
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Ω → Cloud} {P : Measure Ω}
  [IsProbabilityMeasure P] {ρ : Measure Plane} {T d p : ℝ} {j : ℕ}

def count (T : ℝ) := ⌊T ^ (1/3:ℝ)⌋₊
def length (T : ℝ) := T/count T
def remainder (A : ℕ → Ω → Cloud) (T : ℝ) (ω : Ω) :=
  F A ω T - ∑ k ∈ range (count T), piece A (length T) k ω

theorem count_pos (hT : 1 ≤ T) : 0 < count T :=
  Nat.floor_pos.mpr (Real.one_le_rpow hT (by norm_num))

theorem count_bound (hT : 1 ≤ T) : (count T:ℝ) ≤ T ^ (1/3:ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (by linarith) _)

theorem count_limit : Tendsto count atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3))

theorem count_ratio : Tendsto (fun T => (count T:ℝ)/Real.sqrt T) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6))
    (Eventually.of_forall fun T => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have h₀ : 0 < T := by linarith
  change _ ≤ T^(-(1/6:ℝ))
  rw [show -(1/6:ℝ) = 1/3-1/2 by norm_num,Real.rpow_sub h₀,← Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_right (count_bound hT) (Real.sqrt_nonneg _)

theorem length_pos (hT : 1 ≤ T) : 0 < length T :=
  div_pos (by linarith) (Nat.cast_pos.mpr (count_pos hT))

theorem total (hT : 1 ≤ T) : T = (count T:ℝ) * length T := by
  have hc : 0 < (count T:ℝ) := Nat.cast_pos.mpr (count_pos hT)
  unfold length
  field_simp

omit [MeasurableSpace Ω] in
theorem identity (A : ℕ → Ω → Cloud) (hT : 1 ≤ T) :
    remainder A T = error A T (length T) (count T) :=
  (error_eq A (count_pos hT) (total hT)).symm

theorem equation47 (h : Process P A ρ) (hr : Intensity ρ) (hp : 1 ≤ p) :
    (∀ T ≥ 1,
      MemLp (remainder A T) (ENNReal.ofReal p) P ∧
      eLpNorm (remainder A T) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (cutBound p * count T)) ∧
    Tendsto (fun T => (eLpNorm (remainder A T) (ENNReal.ofReal p) P).toReal /
      Real.sqrt T) atTop (𝓝 0) := by
  have hc := cutBound_pos (zero_lt_one.trans_le hp)
  have hs (T : ℝ) (hT : 1 ≤ T) :
      MemLp (remainder A T) (ENNReal.ofReal p) P ∧
      eLpNorm (remainder A T) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (cutBound p * count T) := by
    rw [identity A hT]
    obtain ⟨hm,he⟩ := error_norm h hr (length_pos hT).le (total hT) hp
    refine ⟨hm,he.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ _) hc.le
  refine ⟨hs,?_⟩
  have hl := count_ratio.const_mul (cutBound p)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun T => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs T hT).2).trans_eq
      (ENNReal.toReal_ofReal (by positivity))) (Real.sqrt_nonneg _)

theorem mean_bound (h : Process P A ρ) (hr : Intensity ρ) (hT : 1 ≤ T) :
    0 ≤ (∫ ω, remainder A T ω ∂P) ∧ (∫ ω, remainder A T ω ∂P) ≤ 129 * count T := by
  have hd := (length_pos hT).le
  have hs (k : ℕ) (hk : k ∈ range (count T - 1)) :
      (k:ℝ)*length T ≤ (k+1:ℝ)*length T ∧ (k+1:ℝ)*length T ≤ T := by
    have ht : k+1 ≤ count T := by rw [mem_range] at hk; omega
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hd,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (k+1:ℝ) ≤ count T) hd).trans_eq
        (total hT).symm⟩
  have hi (k : ℕ) (hk : k ∈ range (count T - 1)) :
      Integrable (split A T (length T) k) P :=
    h.integrable_defect hr (hs k hk).1 (hs k hk).2
  rw [identity A hT,error]
  simp_rw [Finset.sum_apply]
  rw [integral_finset_sum _ hi]
  refine ⟨sum_nonneg (fun k hk =>
    integral_nonneg_of_ae (h.defect_nonneg (hs k hk).1 (hs k hk).2)),?_⟩
  refine (sum_le_sum (fun k hk =>
    h.defect_mean_le hr (hs k hk).1 (hs k hk).2)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ _) (by norm_num)

end
end FirstBatch.IV.Poisson.Splits
