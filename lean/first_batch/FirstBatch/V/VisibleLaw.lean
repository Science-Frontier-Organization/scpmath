import FirstBatch.V.Identification

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

def revealedRegion (D : Cap) := {x : Case | visible D x.1}

theorem meas_revealedRegion (D : Cap) : MeasurableSet (revealedRegion D) :=
  measurable_fst ((Set.to_countable {t | visible D t}).measurableSet)

theorem revealed_completion (P : Measure Case) (D : Cap) (y : I) :
    (completion D y P).restrict (revealedRegion D) = P.restrict (revealedRegion D) := by
  ext s hs
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,completion,
    Measure.map_apply (meas_replace _ _) (hs.inter (meas_revealedRegion D))]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_inter_iff,revealedRegion,Set.mem_setOf_eq,time_replace]
  by_cases h : visible D x.1
  · rw [replaceTail,if_pos h]
  · simp only [h,and_false]

theorem revealed_mean (P : Measure Case) (D : Cap) :
    lowerMean D P = ∫ x in revealedRegion D, outcome x ∂P := by
  rw [←integral_indicator (meas_revealedRegion D)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases h : visible D x.1
  · rw [Set.indicator_of_mem (show x ∈ revealedRegion D from h),visibleY,if_pos h]
  · rw [Set.indicator_of_not_mem (show x ∉ revealedRegion D from h),visibleY,if_neg h]

theorem revealed_mass (P : Measure Case) [IsProbabilityMeasure P] (D : Cap) :
    mass D (marginal P) = 1 - P.real (revealedRegion D) := by
  have e : (fun x : Case => latent D x.1) =
      (revealedRegion D)ᶜ.indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases h : visible D x.1 <;> simp [revealedRegion,latent,h]
  rw [mass,marginal_integral,e,integral_indicator_const _ (meas_revealedRegion D).compl,
    measureReal_compl (meas_revealedRegion D)]
  simp

/-- Only the restricted joint law is needed. The total tail mass
follows by normalization, and no time labels on the hidden tail are fixed. -/
theorem identification_visible (D : Cap) (P : Measure Case) [IsProbabilityMeasure P] :
    {x | ∃ Q : Measure Case, IsProbabilityMeasure Q ∧
      Q.restrict (revealedRegion D) = P.restrict (revealedRegion D) ∧ target Q = x} =
    Set.Icc (lowerMean D P) (lowerMean D P + mass D (marginal P)) := by
  ext x
  constructor
  · rintro ⟨Q,i,e,rfl⟩
    letI := i
    have h := interval Q D
    have q : Q.real (revealedRegion D) = P.real (revealedRegion D) := by
      have a := congrArg (fun μ : Measure Case => μ Set.univ) e
      simp only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at a
      exact congrArg ENNReal.toReal a
    rw [revealed_mean,revealed_mass,e,q,←revealed_mean,←revealed_mass] at h
    exact ⟨h.2.1,h.2.2.1⟩
  · rw [←identification D P]
    rintro ⟨Q,i,h,e⟩
    refine ⟨Q,i,?_,e⟩
    simpa only [revealed_completion] using
      congrArg (fun μ : Measure Case => μ.restrict (revealedRegion D)) h

#print axioms identification_visible

end
end FirstBatch.V
