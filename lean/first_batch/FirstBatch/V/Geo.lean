import FirstBatch.V.Model
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Kernel.Defs

/-! # Retry model. The first-success distribution

A positive time is the trial number of the first success. Zero encodes
infinite waiting. Every formula, including the conditional hit identity,
covers both endpoints of the parameter space. -/

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Real
open scoped unitInterval ENNReal
noncomputable section

def geo (q : I) : Measure ℕ :=
  if h : 0 < (q:ℝ) then (geometricMeasure h q.2.2).map Nat.succ else Measure.dirac 0

instance geo_prob (q : I) : IsProbabilityMeasure (geo q) := by
  unfold geo
  split
  next h =>
    letI := isProbabilityMeasureGeometric h q.2.2
    exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  next => infer_instance

@[simp] theorem geo_zero : geo 0 = Measure.dirac 0 := by simp [geo]

theorem geo_never (q : I) : geo q {0} = if (q:ℝ) = 0 then 1 else 0 := by
  rcases q.2.1.eq_or_lt with hz | hp
  · rw [show q = 0 from Subtype.ext hz.symm]
    simp
  · rw [geo,dif_pos hp,if_neg hp.ne',Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    simp [Set.preimage]

theorem geo_succ (q : I) (k : ℕ) :
    geo q {k+1} = ENNReal.ofReal ((1-(q:ℝ))^k * (q:ℝ)) := by
  rcases q.2.1.eq_or_lt with hz | hp
  · rw [show q = 0 from Subtype.ext hz.symm]
    simp
  · rw [geo,dif_pos hp,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : Nat.succ ⁻¹' ({k+1} : Set ℕ) = {k} := by ext t; simp
    rw [he,geometricMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl

theorem geo_succ_real (q : I) (k : ℕ) :
    (geo q).real {k+1} = (1-(q:ℝ))^k * (q:ℝ) := by
  rw [Measure.real,geo_succ,ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr q.2.2) _) q.2.1)]

theorem geo_tail_succ (q : I) (k : ℕ) :
    (geo q).real {t | k+1 ≤ t ∨ t = 0} = (1-(q:ℝ))^k := by
  induction k with
  | zero =>
    rw [show {t : ℕ | 0+1 ≤ t ∨ t = 0} = Set.univ by ext; simp; omega]
    simp
  | succ k ih =>
    have he : {t : ℕ | k+1+1 ≤ t ∨ t = 0} =
        {t | k+1 ≤ t ∨ t = 0} \ {k+1} := by
      ext t
      simp only [Set.mem_setOf,Set.mem_diff,Set.mem_singleton_iff]
      omega
    have hs : ({k+1} : Set ℕ) ⊆ {t | k+1 ≤ t ∨ t = 0} := Set.singleton_subset_iff.mpr (Or.inl le_rfl)
    rw [he,measureReal_diff hs (measurableSet_singleton _),ih,geo_succ_real,pow_succ]
    ring

theorem geo_tail_real (q : I) {j : ℕ} (hj : 0 < j) :
    (geo q).real {t | j ≤ t ∨ t = 0} = (1-(q:ℝ))^(j-1) := by
  cases j with
  | zero => omega
  | succ j => exact geo_tail_succ q j

theorem geo_tail (q : I) {j : ℕ} (hj : 0 < j) :
    geo q {t | j ≤ t ∨ t = 0} = ENNReal.ofReal ((1-(q:ℝ))^(j-1)) := by
  rw [← geo_tail_real q hj,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem geo_hit_real (q : I) {j : ℕ} (hj : 0 < j) :
    (geo q).real {j} = (q:ℝ) * (geo q).real {t | j ≤ t ∨ t = 0} := by
  cases j with
  | zero => omega
  | succ j => rw [geo_succ_real,geo_tail_succ,mul_comm]

theorem geo_hit (q : I) {j : ℕ} (hj : 0 < j) :
    geo q {j} = ENNReal.ofReal (q:ℝ) * geo q {t | j ≤ t ∨ t = 0} := by
  have h := congrArg ENNReal.ofReal (geo_hit_real q hj)
  rwa [ENNReal.ofReal_mul q.2.1,Measure.real,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h

theorem meas_geo_singleton (j : ℕ) : Measurable (fun q : I => geo q {j}) := by
  cases j with
  | zero =>
    simp only [geo_never]
    exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
      measurable_const measurable_const
  | succ k =>
    simp only [geo_succ]
    fun_prop

theorem meas_geo_apply (s : Set ℕ) : Measurable (fun q : I => geo q s) := by
  have he (q : I) : geo q s = ∑' x : s, geo q {x.val} :=
    (tsum_measure_preimage_singleton (μ := geo q) (f := id) (Set.to_countable s)
      (fun y _ => measurableSet_singleton y)).symm
  simp_rw [he]
  exact Measurable.ennreal_tsum fun i => meas_geo_singleton _

@[fun_prop] theorem meas_geo : Measurable geo :=
  Measure.measurable_of_measurable_coe geo fun s _ => meas_geo_apply s

def geoKernel : Kernel I ℕ := ⟨geo,meas_geo⟩

@[simp] theorem geoKernel_apply (q : I) : geoKernel q = geo q := rfl

instance geo_markov : IsMarkovKernel geoKernel := ⟨fun q => geo_prob q⟩

def geoMix (ν : Measure I) : Measure ℕ := Measure.bind ν geo

theorem geoMix_apply (ν : Measure I) (s : Set ℕ) :
    geoMix ν s = ∫⁻ q, geo q s ∂ν :=
  Measure.bind_apply (Set.to_countable s).measurableSet meas_geo.aemeasurable

instance geoMix_prob (ν : Measure I) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (geoMix ν) := by
  constructor
  rw [geoMix_apply]
  simp

theorem geoMix_never (ν : Measure I) : geoMix ν {0} = ν {0} := by
  have he (q : I) : geo q {0} = ({0} : Set I).indicator (fun _ => (1:ℝ≥0∞)) q := by
    rw [geo_never,Set.indicator_apply]
    by_cases h : (q:ℝ) = 0
    · rw [if_pos h,if_pos (Set.mem_singleton_iff.mpr (Subtype.ext h))]
    · rw [if_neg h,if_neg (fun hx => h (congrArg Subtype.val (Set.mem_singleton_iff.mp hx)))]
  rw [geoMix_apply]
  simp only [he,lintegral_indicator (measurableSet_singleton _),setLIntegral_const,one_mul]

/-- The retry weight in (8.1), including the atom at zero. -/
def retryWeight (b : ℝ) (q : I) : ℝ :=
  if (q:ℝ) = 0 then 1 else min 1 (1 / √(b * (q:ℝ)))

def retryRate (b : ℝ) (ν : Measure I) : ℝ := ∫ q, retryWeight b q ∂ν

@[simp] theorem retryWeight_zero (b : ℝ) : retryWeight b 0 = 1 := by simp [retryWeight]

theorem retryWeight_range (b : ℝ) (q : I) :
    0 ≤ retryWeight b q ∧ retryWeight b q ≤ 1 := by
  unfold retryWeight
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_min zero_le_one (by positivity),min_le_left ..⟩

@[fun_prop] theorem meas_retryWeight (b : ℝ) : Measurable (retryWeight b) := by
  unfold retryWeight
  apply Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
  · exact measurable_const
  · fun_prop

theorem retryWeight_sq {b : ℝ} (hb : 0 < b) (q : I) :
    (q:ℝ) * retryWeight b q ^ 2 ≤ 1/b := by
  rcases q.2.1.eq_or_lt with h | h
  · rw [← h,zero_mul]
    positivity
  have ht : retryWeight b q ≤ 1 / √(b * (q:ℝ)) := by
    rw [retryWeight,if_neg h.ne']
    exact min_le_right ..
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (retryWeight_range b q).1 ht 2) h.le).trans_eq ?_
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem retryRate_range (ν : Measure I) [IsProbabilityMeasure ν] (b : ℝ) :
    0 ≤ retryRate b ν ∧ retryRate b ν ≤ 1 :=
  int01 ν (meas_retryWeight b) (retryWeight_range b)

theorem retryWeight_antitone (q : I) {b c : ℝ} (hb : 0 < b) (h : b ≤ c) :
    retryWeight c q ≤ retryWeight b q := by
  unfold retryWeight
  rcases q.2.1.eq_or_lt with hq | hq
  · rw [if_pos hq.symm,if_pos hq.symm]
  rw [if_neg hq.ne',if_neg hq.ne']
  exact min_le_min le_rfl (one_div_le_one_div_of_le (by positivity)
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hq.le)))

theorem retryRate_antitone (ν : Measure I) [IsProbabilityMeasure ν] {b c : ℝ}
    (hb : 0 < b) (h : b ≤ c) : retryRate c ν ≤ retryRate b ν :=
  integral_mono (bounded_int (meas_retryWeight c) (retryWeight_range c))
    (bounded_int (meas_retryWeight b) (retryWeight_range b)) (fun q => retryWeight_antitone q hb h)

end
end FirstBatch.V
