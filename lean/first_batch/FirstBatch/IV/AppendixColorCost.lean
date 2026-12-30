import FirstBatch.IV.AppendixColorMoment

/-! # Appendix C.3 to (5.29) by the individual interval colouring

The estimate uses (C.9) followed by the four direction-pair products
from (C.10). The factor eight consists of two for the colouring and
four for the sum over direction pairs.
-/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset ClockGrid Discrepancy
open Collision (Cell cost cost_measurable)
open scoped ENNReal NNReal Classical
noncomputable section

def unitCost (b k : ℕ) := combined b k ^ (k:ℝ)⁻¹

lemma unitCost_nonneg (b k : ℕ) : 0 ≤ unitCost b k := Real.rpow_nonneg (combined_pos b k) _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {b n k : ℕ} {p : ℝ}

lemma group_norm (h : Process P A volume) (hb : 0 < b) (hp : 1 ≤ p) (n : ℕ)
    (s t : Bool) :
    eLpNorm (group A b n s t) (ENNReal.ofReal p) (P.prod (marks (Edge n))) ≤
      ENNReal.ofReal (unitCost b ⌈p⌉₊ * scale n ^ 5) := by
  have hk := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
  have hp' : ENNReal.ofReal p ≤ (⌈p⌉₊:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil p)
  obtain ⟨hi,he⟩ := group_moment h hb n s t hk
  have hn := group_nonneg A b n s t
  have hm := PPP.positive_memLp (group_measurable h b n s t) hn hk hi
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp' hm.aestronglyMeasurable).trans ?_
  rw [hm.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness),ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (hn _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg fun w => pow_nonneg (hn w) ⌈p⌉₊)
    he (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Real.mul_rpow (combined_pos ..) (pow_nonneg (pow_nonneg (scale_nonneg n) _) _),
    Real.pow_rpow_inv_natCast (pow_nonneg (scale_nonneg n) _) hk.ne']
  rfl

theorem Jrb_norm (h : Process P A volume) (hb : 0 < b) (hp : 1 ≤ p) (n : ℕ) :
    eLpNorm (Jrb A b n (cutoff n)) (ENNReal.ofReal p) (P.prod (marks (Edge n))) ≤
      4 * ENNReal.ofReal (unitCost b ⌈p⌉₊ * scale n ^ 5) := by
  let D := (univ : Finset Bool) ×ˢ (univ : Finset Bool)
  let g := fun j : Bool × Bool => group A b n j.1 j.2
  have e : Jrb A b n (cutoff n) = ∑ j ∈ D, g j := by
    funext z
    rw [Jrb_expand,Finset.sum_apply]
    unfold D
    rw [sum_product]
    rfl
  have hm (j) (_ : j ∈ D) : AEStronglyMeasurable (g j) (P.prod (marks (Edge n))) :=
    (group_measurable h b n j.1 j.2).aestronglyMeasurable
  have h₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [e]
  refine (eLpNorm_sum_le hm h₁).trans ((sum_le_sum (fun j _ =>
    group_norm h hb hp n j.1 j.2)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,show D.card = 4 by decide]
  norm_num

theorem lemma56 (h : Process P A volume) (hb : 0 < b) (hp : 1 ≤ p) (n : ℕ) :
    MemLp (cost A b n) (ENNReal.ofReal p) P ∧
    eLpNorm (cost A b n) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (8 * unitCost b ⌈p⌉₊ * (1 + Real.log ((n:ℝ)+2)) ^ 5) := by
  have he : eLpNorm (cost A b n) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (8 * unitCost b ⌈p⌉₊ * scale n ^ 5) := by
    refine (equationC9 h b n (cutoff n) hp).trans ((mul_le_mul_left'
      (Jrb_norm h hb hp n) 2).trans_eq ?_)
    rw [mul_assoc (8:ℝ),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),← mul_assoc]
    norm_num
  exact ⟨⟨(cost_measurable h b n).aestronglyMeasurable,he.trans_lt ENNReal.ofReal_lt_top⟩,he⟩

#print axioms mixed_indep
#print axioms group_moment
#print axioms Jrb_norm
#print axioms lemma56

end
end FirstBatch.IV.Poisson.ItemColor
