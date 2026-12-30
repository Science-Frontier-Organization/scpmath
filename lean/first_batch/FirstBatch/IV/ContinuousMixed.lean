import FirstBatch.IV.ContinuousExpansion

/-! # Controlling the interior terms by lower moments, equation (3.27) -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {s C : ℝ} {j k i : ℕ}

def halfSum (P : Measure Ω) (A : ℕ → Ω → Cloud) (s : ℝ) :=
  centered P (front A s) + centered P (rear A s s)

lemma Process.center_lower (h : Process P A volume)
    (hs : 0 < s) (hj : j ≤ k) (hc : centerM P A s k ≤ C * Real.sqrt s ^ k) :
    |centerSigned P A s j| ≤ (1+C) * Real.sqrt s ^ j := by
  let X := centered P (front A s)
  have hm := pow_integrable_abs (h.front_power s k)
  have hn := pow_integrable_abs (h.front_power s j)
  have hp := Real.sqrt_pos.mpr hs
  let a := Real.sqrt s
  have hu (ω) : |X ω|^j ≤ (1 + |X ω|^k / a^k)*a^j := by
    rw [← div_pow,← div_le_iff₀ (pow_pos hp j),← div_pow]
    rcases le_total (|X ω|/a) 1 with hl|hl
    · exact le_add_of_le_of_nonneg (pow_le_one₀ (by positivity) hl) (by positivity)
    · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ hl hj)
  have hi : Integrable (fun ω => 1 + |X ω|^k / a^k) P :=
    (integrable_const (1:ℝ)).add (hm.div_const _)
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_pow]
  refine (integral_mono hn (hi.mul_const _) hu).trans ?_
  rw [integral_mul_const,integral_add (integrable_const _) (hm.div_const _),
    integral_const,integral_div,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    ((div_le_iff₀ (pow_pos hp k)).mpr hc)) (pow_nonneg hp.le _)

lemma Process.mixed_bound (h : Process P A volume)
    (hs : 0 < s) (hC : 0 ≤ C) (hc : centerM P A s (k-2) ≤ C * Real.sqrt s ^ (k-2))
    (hi : 0 < i) (hik : i < k) :
    centerSigned P A s i * centerSigned P A s (k-i) ≤ (1+C)^2 * Real.sqrt s ^ k := by
  by_cases h₁ : i = 1
  · rw [h₁,h.centerSigned_one,zero_mul]
    positivity
  by_cases h₂ : k-i = 1
  · rw [h₂,h.centerSigned_one,mul_zero]
    positivity
  have h₃ := h.center_lower hs (show i ≤ k-2 by omega) hc
  have h₄ := h.center_lower hs (show k-i ≤ k-2 by omega) hc
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,← pow_add,Nat.add_sub_of_le hik.le]

theorem Process.equation327 (h : Process P A volume)
    (hs : 0 < s) (hk : Even k) (hk' : 4 ≤ k)
    (hC : 0 ≤ C) (hc : centerM P A s (k-2) ≤ C * Real.sqrt s ^ (k-2)) :
    absoluteMoment P (halfSum P A s) k ≤ 2 * centerM P A s k +
      (2^k * (1+C)^2) * Real.sqrt s ^ k := by
  let L := (1+C)^2 * Real.sqrt s ^ k
  have hL : 0 ≤ L := by unfold L; positivity
  have he : absoluteMoment P (halfSum P A s) k = signedMoment P (halfSum P A s) k := by
    simp only [absoluteMoment,signedMoment,hk.pow_abs]
  rw [he,halfSum,(h.equation326 hs.le hs.le k).2]
  calc
    _ ≤ ∑ i ∈ range (k+1), ((if i = k then centerM P A s k else 0) +
        (if i = 0 then centerM P A s k else 0) + L * (k.choose i:ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      by_cases h₁ : i = k
      · simp [h₁,show k ≠ 0 by omega,centerSigned_even _ _ _ hk,centerSigned_zero,hL]
      by_cases h₂ : i = 0
      · simp [h₂,show 0 ≠ k by omega,centerSigned_even _ _ _ hk,centerSigned_zero,hL]
      rw [if_neg h₁,if_neg h₂,zero_add,zero_add]
      exact mul_le_mul_of_nonneg_right (h.mixed_bound hs hC hc (by omega) (by omega))
        (by positivity)
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,Nat.sum_range_choose]
      simp [L]
      ring

end
end FirstBatch.IV.Poisson
