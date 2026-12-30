import FirstBatch.IV.PPPAddPoint
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # A marked point measure for ordered interval collections -/

namespace FirstBatch.IV.Poisson.AddOne.Series
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {S : Type*} [MeasurableSpace S] {N : ℕ} {D : Set Plane}

def mark (X : S → Cloud) (D : Set Plane) (s : S) : Measure (S × Plane) :=
  ∑ z ∈ (X s).filter (fun p => p ∈ D), Measure.dirac (s,z)

lemma mark_rectangle (X : S → Cloud) (D : Set Plane) (s : S)
    {U : Set S} {B : Set Plane} (mU : MeasurableSet U) (mB : MeasurableSet B) :
    mark X D s (U ×ˢ B) =
      U.indicator (fun x => (countIn (B ∩ D) (X x):ℝ≥0∞)) s := by
  rw [mark,Measure.finset_sum_apply]
  simp_rw [Measure.dirac_apply' _ (mU.prod mB)]
  by_cases hs : s ∈ U
  · rw [Set.indicator_of_mem hs]
    have he : (((X s).filter (fun z => z ∈ D)).filter (fun z => z ∈ B)).card =
        countIn (B ∩ D) (X s) := by
      unfold countIn
      apply congrArg Finset.card
      ext z
      simp [and_assoc,and_left_comm,and_comm]
    rw [← he,card_filter,Nat.cast_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ B <;> simp [Set.indicator,hs,hz]
  · simp [Set.indicator,hs]

lemma mark_univ (X : S → Cloud) (D : Set Plane) (s : S) :
    mark X D s Set.univ = (countIn D (X s):ℝ≥0∞) := by
  simpa using mark_rectangle X D s MeasurableSet.univ MeasurableSet.univ

instance mark_finite (X : S → Cloud) (D : Set Plane) (s : S) :
    IsFiniteMeasure (mark X D s) where
  measure_univ_lt_top := by rw [mark_univ]; finiteness

lemma mark_measurable {X : S → Cloud} (mX : Measurable[_,space (triangle N)] X)
    (mD : MeasurableSet D) (hD : D ⊆ triangle N) : Measurable (mark X D) := by
  have hc {B : Set Plane} (mB : MeasurableSet B) (hB : B ⊆ triangle N) :
      Measurable (fun s => (countIn B (X s):ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp ((Observation.counts mB hB).comp mX)
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨U,mU,B,mB,rfl⟩
    change MeasurableSet U at mU
    change MeasurableSet B at mB
    simp_rw [mark_rectangle _ _ _ mU mB]
    exact (hc (mB.inter mD) (Set.inter_subset_right.trans hD)).indicator mU
  · simp_rw [mark_univ]
    exact hc mD hD

lemma mark_lintegral (X : S → Cloud) (D : Set Plane) (s : S)
    {f : S × Plane → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ v, f v ∂mark X D s) = ∑ z ∈ (X s).filter (fun p => p ∈ D), f (s,z) := by
  rw [mark,lintegral_finset_sum_measure]
  exact sum_congr rfl fun _ _ => lintegral_dirac' _ mf

lemma mark_sum_measurable {X : S → Cloud} (mX : Measurable[_,space (triangle N)] X)
    (mD : MeasurableSet D) (hD : D ⊆ triangle N) {f : S × Plane → ℝ≥0∞} (mf : Measurable f) :
    Measurable (fun s => ∑ z ∈ (X s).filter (fun p => p ∈ D), f (s,z)) := by
  simp_rw [← mark_lintegral X D _ mf]
  exact (Measure.measurable_lintegral mf).comp (mark_measurable mX mD hD)

end
end FirstBatch.IV.Poisson.AddOne.Series
