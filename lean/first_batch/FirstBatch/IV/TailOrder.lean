import FirstBatch.IV.LayerCake

/-! # The exponent range in the tail-to-moment implication

Equation (A.7) is used only at positive exponents. Upper tail control
alone does not imply the analogous assertion for negative powers.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace FirstBatch.IV

noncomputable section

/-- On the interval (0,1] with uniform probability, all upper tails
vanish from 1 on, but the inverse moment is infinite. -/
theorem negative_order_counterexample :
    ∃ (P : Measure ℝ) (Z : ℝ → ℝ), IsProbabilityMeasure P ∧
      Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧ (∀ᵐ x ∂P, 0 < Z x) ∧
      (∀ t : ℝ, 1 ≤ t → P {x | t < Z x} = 0) ∧
      ¬ Integrable (fun x => Z x ^ (-1:ℝ)) P := by
  let P : Measure ℝ := volume.restrict (Ioc 0 1)
  have hp : IsProbabilityMeasure P := by
    constructor
    simp [P,Real.volume_Ioc]
  let Z : ℝ → ℝ := fun x => max x 0
  have ha : ∀ᵐ x ∂P, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  refine ⟨P,Z,hp,measurable_id.max measurable_const,fun x => le_max_right x 0,
    ha.mono (fun x hx => hx.1.trans_le (le_max_left _ _)),?_,?_⟩
  · intro t ht
    refine measure_mono_null ?_ (ae_iff.mp ha)
    intro x hx hm
    exact not_lt.mpr (max_le (hm.2.trans ht) (zero_le_one.trans ht)) hx
  · intro hi
    have he : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
      refine hi.congr ?_
      filter_upwards [ha] with x hx
      rw [Real.rpow_neg_one]
      exact congrArg Inv.inv (max_eq_left hx.1.le)
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0:ℝ) ≤ 1),
      intervalIntegrable_inv_iff] at he
    simp at he

/-- The zeroth moment exists, but the prefactor in (A.7) would give zero. -/
theorem zeroth_order_formula_fails :
    (∫ _x : ℝ, (1:ℝ) ^ (0:ℝ) ∂Measure.dirac (0:ℝ)) ≠
      0 * ∫ t : ℝ in Ioi 0, t ^ ((0:ℝ)-1) * (Measure.dirac (0:ℝ)).real {_x | t < 1} := by
  simp

end
end FirstBatch.IV
