import FirstBatch.V.GeoCompare
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # The distribution in (8.14)

The premise is exactly the distribution function on [0,b₀]. We construct
an example with this distribution and derive the density and absence of
atoms for any probability satisfying that premise. -/

namespace FirstBatch.V
open MeasureTheory Real Filter Set
open scoped unitInterval ENNReal
noncomputable section

structure PowerLaw (ν : Measure I) (β b₀ : ℝ) : Prop where
  exponent : 0 < β
  cutoff : 0 < b₀
  bound : b₀ ≤ 1
  cdf : ∀ x ∈ Icc (0:ℝ) b₀, ν.real {q | (q:ℝ) ≤ x} = (x/b₀)^β

namespace PowerLaw

variable {ν : Measure I} {β b₀ : ℝ}

theorem exists_measure (hβ : 0 < β) (hb : 0 < b₀) (hu : b₀ ≤ 1) :
    ∃ ν : Measure I, IsProbabilityMeasure ν ∧ PowerLaw ν β b₀ := by
  let f : I → I := fun u => ⟨b₀ * (u:ℝ)^(β⁻¹),
    mul_nonneg hb.le (rpow_nonneg u.2.1 _),
    mul_le_one₀ hu (rpow_nonneg u.2.1 _) (rpow_le_one u.2.1 u.2.2 (by positivity))⟩
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    fun_prop
  refine ⟨volume.map f,⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,
    measure_univ]⟩,hβ,hb,hu,?_⟩
  intro x hx
  have hs : MeasurableSet {q : I | (q:ℝ) ≤ x} := measurableSet_le measurable_subtype_coe measurable_const
  have he : f ⁻¹' {q : I | (q:ℝ) ≤ x} = {u : I | (u:ℝ) ≤ (x/b₀)^β} := by
    ext u
    change b₀ * (u:ℝ)^(β⁻¹) ≤ x ↔ _
    rw [mul_comm,← le_div_iff₀ hb,← rpow_le_rpow_iff (rpow_nonneg u.2.1 _)
      (div_nonneg hx.1 hb.le) hβ,rpow_inv_rpow u.2.1 hβ.ne']
    rfl
  rw [Measure.real,Measure.map_apply hf hs,he]
  exact coin _ (rpow_nonneg (div_nonneg hx.1 hb.le) β)
    (rpow_le_one (div_nonneg hx.1 hb.le) ((div_le_one hb).mpr hx.2) hβ.le)

def density (β b₀ x : ℝ) := (β / b₀^β) * x^(β-1)

def densityLaw (β b₀ : ℝ) :=
  (volume.restrict (Ioc (0:ℝ) b₀)).withDensity (fun x => ENNReal.ofReal (density β b₀ x))

@[fun_prop] theorem meas_density (β b₀ : ℝ) : Measurable (density β b₀) := by
  unfold density
  fun_prop

variable (h : PowerLaw ν β b₀)
include h

theorem density_pos {x : ℝ} (hx : 0 < x) : 0 < density β b₀ x :=
  mul_pos (div_pos h.exponent (rpow_pos_of_pos h.cutoff _)) (rpow_pos_of_pos hx _)

theorem int_density (x : ℝ) :
    IntervalIntegrable (density β b₀) volume 0 x :=
  (intervalIntegral.intervalIntegrable_rpow' (show -1 < β-1 by linarith [h.exponent])).const_mul _

theorem density_cdf {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, density β b₀ t) = (x/b₀)^β := by
  have ht := h.exponent
  have hb := h.cutoff
  unfold density
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,zero_rpow ht.ne',sub_zero,div_rpow hx hb.le]
  field_simp
  ring

theorem densityLaw_apply (x : ℝ) (hx : x ≤ b₀) :
    densityLaw β b₀ (Iic x) = ENNReal.ofReal ((max x 0 / b₀)^β) := by
  have he : Iic x ∩ Ioc (0:ℝ) b₀ = Ioc 0 x := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun g => ⟨g.2.1,g.1⟩,fun g => ⟨g.2,g.1,g.2.trans hx⟩⟩
  rw [densityLaw,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he]
  rcases le_total x 0 with hn | hn
  · rw [Ioc_eq_empty_of_le hn,max_eq_right hn,zero_div,zero_rpow h.exponent.ne']
    simp
  · rw [max_eq_left hn,← h.density_cdf hn,intervalIntegral.integral_of_le hn,
      ofReal_integral_eq_lintegral_ofReal (h.int_density x).1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (h.density_pos ht.1).le

theorem densityLaw_univ : densityLaw β b₀ univ = 1 := by
  have he : densityLaw β b₀ univ = densityLaw β b₀ (Iic b₀) := by
    rw [densityLaw,withDensity_apply _ MeasurableSet.univ,withDensity_apply _ measurableSet_Iic,
      Measure.restrict_univ,Measure.restrict_restrict measurableSet_Iic,
      inter_eq_right.mpr Ioc_subset_Iic_self]
  rw [he,h.densityLaw_apply _ le_rfl,max_eq_left h.cutoff.le,div_self h.cutoff.ne',
    one_rpow,ENNReal.ofReal_one]

variable [IsProbabilityMeasure ν]

theorem map_eq : ν.map (fun q : I => (q:ℝ)) = densityLaw β b₀ := by
  let μ := ν.map (fun q : I => (q:ℝ))
  have hu : μ univ = 1 := by
    rw [show μ = _ from rfl,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ,measure_univ]
  haveI : IsProbabilityMeasure μ := ⟨hu⟩
  have he (x) (hx : x ∈ Icc 0 b₀) : μ (Iic x) = ENNReal.ofReal ((x/b₀)^β) := by
    rw [← h.cdf x hx,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact Measure.map_apply measurable_subtype_coe measurableSet_Iic
  apply Measure.ext_of_Iic μ
  intro x
  rcases le_total x b₀ with hx | hx
  · rw [h.densityLaw_apply x hx]
    rcases le_total 0 x with hn | hn
    · rw [max_eq_left hn]
      exact he x ⟨hn,hx⟩
    · have hz := he 0 ⟨le_rfl,h.cutoff.le⟩
      rw [zero_div,zero_rpow h.exponent.ne',ENNReal.ofReal_zero] at hz
      rw [max_eq_right hn,zero_div,zero_rpow h.exponent.ne',ENNReal.ofReal_zero]
      exact measure_mono_null (Iic_subset_Iic.mpr hn) hz
  · have hl := he b₀ ⟨h.cutoff.le,le_rfl⟩
    rw [div_self h.cutoff.ne',one_rpow,ENNReal.ofReal_one] at hl
    have hr := h.densityLaw_apply b₀ le_rfl
    rw [max_eq_left h.cutoff.le,div_self h.cutoff.ne',one_rpow,ENNReal.ofReal_one] at hr
    have hm : Iic b₀ ⊆ Iic x := Iic_subset_Iic.mpr hx
    exact (le_antisymm ((measure_mono (subset_univ _)).trans_eq hu)
      (hl.ge.trans (measure_mono hm))).trans
        (le_antisymm ((measure_mono (subset_univ _)).trans_eq h.densityLaw_univ)
          (hr.ge.trans (measure_mono hm))).symm

theorem no_atoms (x : ℝ) : ν {q | (q:ℝ) = x} = 0 := by
  have he : {q : I | (q:ℝ) = x} = (fun q : I => (q:ℝ)) ⁻¹' {x} := rfl
  rw [he,← Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),h.map_eq]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton _)

theorem atom_zero : ν {0} = 0 := by
  rw [show ({0} : Set I) = {q : I | (q:ℝ) = 0} by
    ext q
    exact ⟨fun h => congrArg Subtype.val (Set.mem_singleton_iff.mp h),
      fun h => Set.mem_singleton_iff.mpr (Subtype.ext h)⟩]
  exact h.no_atoms 0

theorem strict_cdf (x : ℝ) (hx : x ∈ Icc 0 b₀) :
    ν.real {q | (q:ℝ) < x} = (x/b₀)^β := by
  have he : {q : I | (q:ℝ) < x} = {q : I | (q:ℝ) ≤ x} \ {q : I | (q:ℝ) = x} := by
    ext q
    exact lt_iff_le_and_ne (a := (q:ℝ)) (b := x)
  rw [he,Measure.real,measure_diff_null (h.no_atoms _)]
  exact h.cdf x hx

theorem integral (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ q, f (q:ℝ) ∂ν) = ∫ x in (0:ℝ)..b₀, density β b₀ x * f x := by
  rw [← integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,h.map_eq,
    densityLaw,integral_withDensity_eq_integral_toReal_smul
      (meas_density _ _).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le h.cutoff.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [ENNReal.toReal_ofReal (h.density_pos hx.1).le,smul_eq_mul]

end PowerLaw
end
end FirstBatch.V
