import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Appendix A.5. Polynomial tails and positive real moments -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal

namespace FirstBatch.IV

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℝ} {p q C : ℝ}

/-- The right hand integrand of (A.7). -/
def tailWeight (P : Measure Ω) (Z : Ω → ℝ) (p t : ℝ) : ℝ :=
  t ^ (p-1) * P.real {ω | t < Z ω}

theorem tailWeight_measurable (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (p : ℝ) :
    Measurable (tailWeight P Z p) := by
  have hm : Antitone (fun t => P.real {ω | t < Z ω}) :=
    fun _ _ h => measureReal_mono (fun _ he => lt_of_le_of_lt h he)
  exact (measurable_id.pow_const (p-1)).mul hm.measurable

theorem tailWeight_nonneg (P : Measure Ω) (Z : Ω → ℝ) (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tailWeight P Z p t :=
  mul_nonneg (Real.rpow_nonneg ht _) measureReal_nonneg

theorem tailWeight_lintegral (hz : 0 ≤ᵐ[P] Z) (hm : AEMeasurable Z P) (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂P =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, ENNReal.ofReal (tailWeight P Z p t) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P hz hm hp]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := Real.rpow_nonneg (mem_Ioi.mp ht).le (p-1)
  rw [tailWeight, ENNReal.ofReal_mul h,measureReal_def,ENNReal.ofReal_toReal (by finiteness),mul_comm]

theorem tailWeight_bounded (hp : 0 < p) :
    IntegrableOn (tailWeight P Z p) (Ioc 0 1) ∧
    (∫ t in Ioc 0 1, tailWeight P Z p t) ≤ 1/p := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (p-1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p-1)).1
  have hb : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1),
      ‖tailWeight P Z p t‖ ≤ t ^ (p-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := (mem_Ioc.mp ht).1.le
    rw [Real.norm_eq_abs,abs_of_nonneg (tailWeight_nonneg P Z p ht'),tailWeight]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht' _) measureReal_le_one
  have ht := Integrable.mono' hi (tailWeight_measurable P Z p).aestronglyMeasurable hb
  refine ⟨ht,(integral_mono_ae ht hi (hb.mono (fun t h => (le_abs_self _).trans h))).trans ?_⟩
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    integral_rpow (Or.inl (by linarith : -1 < p-1))]
  simp [Real.zero_rpow hp.ne']

theorem tailWeight_unbounded (hpq : p < q)
    (htail : ∀ t : ℝ, 1 ≤ t → P.real {ω | t < Z ω} ≤ C * t ^ (-q)) :
    IntegrableOn (tailWeight P Z p) (Ioi 1) ∧
    (∫ t in Ioi 1, tailWeight P Z p t) ≤ C/(q-p) := by
  have hex : p-1-q < -1 := by linarith
  have hi : IntegrableOn (fun t : ℝ => C * t ^ (p-1-q)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hex zero_lt_one).const_mul _
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)),
      ‖tailWeight P Z p t‖ ≤ C * t ^ (p-1-q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
    rw [Real.norm_eq_abs,abs_of_nonneg (tailWeight_nonneg P Z p ht'.le),tailWeight,
      sub_eq_add_neg (p-1) q,Real.rpow_add ht',mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (htail t (mem_Ioi.mp ht).le) (Real.rpow_nonneg ht'.le _)
  have ht := Integrable.mono' hi (tailWeight_measurable P Z p).aestronglyMeasurable hb
  refine ⟨ht,(integral_mono_ae ht hi (hb.mono (fun t h => (le_abs_self _).trans h))).trans ?_⟩
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hex zero_lt_one,
    show p-1-q+1 = -(q-p) by ring,Real.one_rpow,neg_div_neg_eq,mul_one_div]

/-- (A.7) with strict tails, both integrability statements and a uniform explicit bound. -/
theorem equationA7 (hz : 0 ≤ᵐ[P] Z) (hm : AEMeasurable Z P) (hp : 0 < p) (hpq : p < q)
    (htail : ∀ t : ℝ, 1 ≤ t → P.real {ω | t < Z ω} ≤ C * t ^ (-q)) :
    Integrable (fun ω => Z ω ^ p) P ∧
    IntegrableOn (fun t : ℝ => t ^ (p-1) * P.real {ω | t < Z ω}) (Ioi 0) ∧
    (∫ ω, Z ω ^ p ∂P) = p * ∫ t : ℝ in Ioi 0, t ^ (p-1) * P.real {ω | t < Z ω} ∧
    (∫ ω, Z ω ^ p ∂P) ≤ 1 + p*C/(q-p) := by
  obtain ⟨i₁,h₁⟩ := tailWeight_bounded (P := P) (Z := Z) hp
  obtain ⟨i₂,h₂⟩ := tailWeight_unbounded hpq htail
  have hi : IntegrableOn (tailWeight P Z p) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
    exact ⟨i₁,i₂⟩
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] tailWeight P Z p :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => tailWeight_nonneg P Z p (mem_Ioi.mp ht).le
  have he := tailWeight_lintegral hz hm hp
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  have hu : 0 ≤ᵐ[P] fun ω => Z ω ^ p := hz.mono fun _ h => Real.rpow_nonneg h _
  have hx : Integrable (fun ω => Z ω ^ p) P := by
    refine ⟨(hm.pow_const p).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hu).mpr ?_⟩
    rw [he]
    finiteness
  have hy : (∫ ω, Z ω ^ p ∂P) = p * ∫ t in Ioi 0, tailWeight P Z p t := by
    rw [integral_eq_lintegral_of_nonneg_ae hu hx.aestronglyMeasurable,he, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]
  refine ⟨hx,hi,hy,?_⟩
  rw [hy,← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i₁ i₂]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp.le).trans ?_
  rw [mul_add,mul_one_div_cancel hp.ne',mul_div_assoc]

end FirstBatch.IV
