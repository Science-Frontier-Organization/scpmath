import FirstBatch.V.GeoPower

/-! # When is the average wait finite?

We use extended real moments so that the point q = 0 contributes an
infinite waiting time. This convention also detects an atom at zero in
the criterion for the usual square-root estimation rate. -/

namespace FirstBatch.V
open MeasureTheory Real Filter Set
open scoped unitInterval ENNReal
noncomputable section

def inverseMoment (a : ℝ) (q : I) : ℝ≥0∞ := (ENNReal.ofReal (q:ℝ)) ^ (-a)

def retryMoment (a : ℝ) (ν : Measure I) := ∫⁻ q, inverseMoment a q ∂ν

@[fun_prop] theorem meas_inverseMoment (a : ℝ) : Measurable (inverseMoment a) := by
  unfold inverseMoment
  fun_prop

theorem inverseMoment_zero {a : ℝ} (ha : 0 < a) : inverseMoment a 0 = ∞ := by
  unfold inverseMoment
  rw [show ((0:I):ℝ) = 0 from rfl,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ha)]

theorem inverseMoment_pos (a : ℝ) {q : I} (hq : 0 < (q:ℝ)) :
    inverseMoment a q = ENNReal.ofReal ((q:ℝ)^(-a)) := ENNReal.ofReal_rpow_of_pos hq

theorem retry_mean (ν : Measure I) :
    (∫⁻ t, retryTime t ∂geoMix ν) = retryMoment 1 ν := by
  unfold geoMix retryMoment
  rw [Measure.lintegral_bind meas_geo.aemeasurable (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun q => ?_
  rcases q.2.1.eq_or_lt with hq|hq
  · rw [show q = 0 from Subtype.ext hq.symm,geo_lintegral_zero,inverseMoment_zero one_pos]
  · rw [geo_lintegral hq,inverseMoment_pos _ hq,rpow_neg_one,one_div]

theorem retryMoment_finite_iff (ν : Measure I) {a : ℝ} (ha : 0 < a) :
    retryMoment a ν < ∞ ↔ ν {0} = 0 ∧ Integrable (fun q : I => (q:ℝ)^(-a)) ν := by
  have hn : ∀ᵐ q : I ∂ν, 0 ≤ (q:ℝ)^(-a) :=
    Eventually.of_forall fun q => rpow_nonneg q.2.1 _
  have hm : Measurable (fun q : I => (q:ℝ)^(-a)) := by fun_prop
  have hiff (hz : ν {0} = 0) :
      retryMoment a ν < ∞ ↔ Integrable (fun q : I => (q:ℝ)^(-a)) ν := by
    have he : ∀ᵐ q : I ∂ν, 0 < (q:ℝ) := by
      rw [ae_iff]
      apply measure_mono_null _ hz
      intro q hq
      exact Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm (not_lt.mp hq) q.2.1))
    have hi : retryMoment a ν = ∫⁻ q, ENNReal.ofReal ((q:ℝ)^(-a)) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [he] with q hq
      exact inverseMoment_pos a hq
    rw [hi,Integrable,and_iff_right hm.aestronglyMeasurable,hasFiniteIntegral_iff_ofReal hn]
  constructor
  · intro hf
    have hz : ν {0} = 0 := by
      have he := ae_lt_top (meas_inverseMoment a) (show retryMoment a ν ≠ ∞ from hf.ne)
      rw [ae_iff] at he
      apply measure_mono_null _ he
      rintro q hq
      rw [Set.mem_singleton_iff] at hq
      rw [Set.mem_setOf_eq,hq,inverseMoment_zero ha]
      exact lt_irrefl _
    exact ⟨hz,(hiff hz).mp hf⟩
  · rintro ⟨hz,hi⟩
    exact (hiff hz).mpr hi

theorem retry_mean_finite_iff (ν : Measure I) :
    (∫⁻ t, retryTime t ∂geoMix ν) < ∞ ↔
      ν {0} = 0 ∧ Integrable (fun q : I => 1/(q:ℝ)) ν := by
  rw [retry_mean,retryMoment_finite_iff ν one_pos]
  simp only [rpow_neg_one,one_div]

namespace PowerLaw
variable {ν : Measure I} [IsProbabilityMeasure ν] {β b₀ : ℝ}
variable (h : PowerLaw ν β b₀)
include h

theorem moment_lt_top_iff {a : ℝ} (ha : 0 < a) :
    retryMoment a ν < ∞ ↔ a < β := by
  have hm : Measurable (fun x : ℝ => x^(-a)) := by fun_prop
  rw [retryMoment_finite_iff ν ha,and_iff_right h.atom_zero]
  change Integrable ((fun x : ℝ => x^(-a)) ∘ fun q : I => (q:ℝ)) ν ↔ _
  rw [← integrable_map_measure hm.aestronglyMeasurable measurable_subtype_coe.aemeasurable,
    h.map_eq,densityLaw,integrable_withDensity_iff_integrable_smul' (meas_density _ _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun x => (ENNReal.ofReal (density β b₀ x)).toReal • x^(-a)) =ᶠ[
      ae (volume.restrict (Ioc (0:ℝ) b₀))] (fun x => β/b₀^β * x^(β-1-a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [ENNReal.toReal_ofReal (h.density_pos hx.1).le,smul_eq_mul,density,mul_assoc,
      sub_eq_add_neg (β-1) a,rpow_add hx.1]
  have hp := div_pos h.exponent (rpow_pos_of_pos h.cutoff β)
  rw [integrable_congr he,integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne')]
  change IntegrableOn (fun x : ℝ => x^(β-1-a)) (Ioc 0 b₀) volume ↔ _
  rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff h.cutoff]
  constructor <;> intro he' <;> linarith

theorem mean_finite_iff : (∫⁻ t, retryTime t ∂geoMix ν) < ∞ ↔ 1 < β := by
  rw [retry_mean,h.moment_lt_top_iff one_pos]

theorem root_moment_finite_iff : retryMoment (1/2) ν < ∞ ↔ 1/2 < β :=
  h.moment_lt_top_iff (by norm_num)

theorem mean_infinite (hb : β ≤ 1) : (∫⁻ t, retryTime t ∂geoMix ν) = ∞ := by
  exact top_unique (not_lt.mp fun hf => (not_lt.mpr hb) (h.mean_finite_iff.mp hf))

end PowerLaw
end
end FirstBatch.V
