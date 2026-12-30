import FirstBatch.IV.PPPAddSeriesLaw
import FirstBatch.IV.PPPAddSeriesComb

/-! # Joint measurability and the recursion for the expected coefficients -/

namespace FirstBatch.IV.Poisson.AddOne.Series
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {N : ℕ} {t : ℝ}

def earlierTime (N : ℕ) (z : Plane) : ℝ := if z ∈ triangle N then z.1 else -1

lemma earlierTime_measurable (N : ℕ) : Measurable (earlierTime N) :=
  Measurable.ite (PPP.measurable_triangle N) measurable_fst measurable_const

lemma earlierTime_lt (N : ℕ) (z : Plane) : earlierTime N z < N := by
  unfold earlierTime
  split
  · rename_i h
    exact h.2.1.trans h.2.2
  · linarith [(Nat.cast_nonneg N : 0 ≤ (N:ℝ))]

lemma coeff_as_mark (k : ℕ) (C : Cloud) (ht : t < N) :
    (coeff (k+1) t C:ℝ≥0∞) =
      ∑ z ∈ C.filter (fun p => p ∈ triangle N),
        if z.2 ≤ t then (coeff k (earlierTime N z) C:ℝ≥0∞) else 0 := by
  have he : windowPoints 0 t C =
      (C.filter (fun p => p ∈ triangle N)).filter (fun z => z.2 ≤ t) := by
    ext z
    simp only [windowPoints,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_lt ht⟩,h.2.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩⟩
  rw [coeff_step,Nat.cast_sum,← sum_filter,← he]
  refine sum_congr rfl fun z hz => ?_
  have hv : z ∈ triangle N := wedge_subset le_rfl ht (mem_filter.mp hz).2
  rw [earlierTime,if_pos hv]

theorem coeff_measurable (k : ℕ) {S : Type*} [MeasurableSpace S] {X : S → Cloud}
    (mX : Measurable[_,space (triangle N)] X) {r : S → ℝ} (mr : Measurable r)
    (hr : ∀ s, r s < N) :
    Measurable (fun s => (coeff k (r s) (X s):ℝ≥0∞)) := by
  induction k generalizing S with
  | zero => simp [coeff_zero]
  | succ k ih =>
    let Y := fun v : S × Plane => X v.1
    let t := fun v : S × Plane => earlierTime N v.2
    let g := fun v : S × Plane =>
      if v.2.2 ≤ r v.1 then (coeff k (t v) (Y v):ℝ≥0∞) else 0
    have mY : Measurable[_,space (triangle N)] Y := mX.comp measurable_fst
    have mt : Measurable t := (earlierTime_measurable N).comp measurable_snd
    have mg : Measurable g := Measurable.ite
      (measurableSet_le measurable_snd.snd (mr.comp measurable_fst))
      (ih mY mt (fun _ => earlierTime_lt _ _)) measurable_const
    have hv := mark_sum_measurable mX (PPP.measurable_triangle N) (Set.Subset.refl _) mg
    have he (s : S) : (coeff (k+1) (r s) (X s):ℝ≥0∞) =
        ∑ z ∈ (X s).filter (fun p => p ∈ triangle N), g (s,z) := coeff_as_mark k _ (hr s)
    simp_rw [he]
    exact hv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Cloud} {ν : Measure Plane}

theorem expectation_step (h : Window P X ν (triangle N)) (k : ℕ) (ht : t < N) :
    (∫⁻ ω, (coeff (k+1) t (X ω):ℝ≥0∞) ∂P) =
      ∫⁻ z in wedge 0 t, ∫⁻ ω, (coeff k z.1 (X ω):ℝ≥0∞) ∂P ∂ν := by
  letI := space (triangle N)
  let f := fun v : Cloud × Plane => (coeff k (earlierTime N v.2) v.1:ℝ≥0∞)
  have mf : Measurable f := coeff_measurable k measurable_fst
    ((earlierTime_measurable N).comp measurable_snd) (fun _ => earlierTime_lt _ _)
  have md := wedge_measurable 0 t
  have hd := wedge_subset le_rfl ht
  refine Eq.trans ?_ ((marked_mecke h md hd mf).trans ?_)
  · refine lintegral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    have he : (X ω).filter (fun p => p ∈ wedge 0 t) = windowPoints 0 t (X ω) := by
      ext z
      simp [wedge,windowPoints]
    rw [coeff_step,Nat.cast_sum,he]
    refine sum_congr rfl fun z hz => ?_
    have hv : z ∈ triangle N := hd (mem_filter.mp hz).2
    simp only [f,earlierTime,if_pos hv]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem md] with z hz
    simp only [f,earlierTime,if_pos (hd hz),coeff_insert _ _ hz.2.1]

end
end FirstBatch.IV.Poisson.AddOne.Series
