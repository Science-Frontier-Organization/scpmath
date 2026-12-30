import FirstBatch.V.Model
import FirstBatch.V.Products

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

def Compatible (F : Measure ℕ) (P : Measure Case) := IsProbabilityMeasure P ∧ marginal P = F

def replaceTail (D : Cap) (y : I) (x : Case) : Case :=
  if visible D x.1 then x else (x.1,y)
def completion (D : Cap) (y : I) (P : Measure Case) := P.map (replaceTail D y)

@[fun_prop] theorem meas_replace (D : Cap) (y : I) : Measurable (replaceTail D y) := by
  have m : MeasurableSet {x : Case | visible D x.1} :=
    measurable_fst ((Set.to_countable {t | visible D t}).measurableSet)
  exact Measurable.ite m measurable_id (measurable_fst.prodMk measurable_const)

theorem completion_law (D : Cap) (y : I) (P : Measure Case) :
    MeasurePreserving (replaceTail D y) P (completion D y P) := ⟨meas_replace _ _,rfl⟩

instance completion_prob (D : Cap) (y : I) (P : Measure Case) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (completion D y P) :=
  ⟨by rw [completion,Measure.map_apply (meas_replace _ _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

@[simp] theorem time_replace (D : Cap) (y : I) (x : Case) : (replaceTail D y x).1 = x.1 := by
  unfold replaceTail
  split_ifs <;> rfl

theorem replace_twice (D : Cap) (z y : I) (P : Measure Case) :
    completion D z (completion D y P) = completion D z P := by
  unfold completion
  rw [Measure.map_map (meas_replace _ _) (meas_replace _ _)]
  congr 1
  funext x
  by_cases h : visible D x.1
  · rw [Function.comp_apply,replaceTail,if_pos (by simpa only [time_replace])]
    simp only [replaceTail,if_pos h]
  · simp [Function.comp_apply,replaceTail,h]

@[simp] theorem marginal_completion (D : Cap) (y : I) (P : Measure Case) :
    marginal (completion D y P) = marginal P := by
  rw [marginal,completion,Measure.map_map measurable_fst (meas_replace _ _)]
  simp [Function.comp_def,marginal]

theorem completion_mean (D : Cap) (y : I) (P : Measure Case) [IsProbabilityMeasure P] :
    target (completion D y P) = lowerMean D P + (y:ℝ) * mass D (marginal P) := by
  have e (x : Case) : outcome (replaceTail D y x) = visibleY D x + (y:ℝ)*latent D x.1 := by
    simp only [replaceTail,visibleY,latent]
    split_ifs <;> simp [outcome]
  have i := bounded_int (μ:=P) (measurable_visible D) (visible_range D)
  have k : Integrable (fun x : Case => latent D x.1) P :=
    bounded_int ((measurable_of_countable (latent D)).comp measurable_fst)
      (C:=1) (fun x => latent_range D x.1)
  rw [target,←pull (completion_law D y P) measurable_outcome,mass,marginal_integral]
  simp only [e]
  rw [integral_add i (k.const_mul _),integral_const_mul,lowerMean]

/-- Recording the visible outcomes and a dummy zero elsewhere retains
their entire law and the time marginal. The achievable means fill the interval. -/
theorem identification (D : Cap) (P : Measure Case) [IsProbabilityMeasure P] :
    {x | ∃ Q : Measure Case, IsProbabilityMeasure Q ∧
      completion D 0 Q = completion D 0 P ∧ target Q = x} =
    Set.Icc (lowerMean D P) (lowerMean D P + mass D (marginal P)) := by
  ext x
  constructor
  · rintro ⟨Q,i,e,rfl⟩
    letI := i
    have m : marginal Q = marginal P := by
      simpa using congrArg marginal e
    have l : lowerMean D Q = lowerMean D P := by
      simpa [completion_mean] using congrArg target e
    have a := interval Q D
    rw [m,l] at a
    exact ⟨a.2.1,a.2.2.1⟩
  · rintro ⟨lo,hi⟩
    let u := mass D (marginal P)
    have hu : 0 ≤ u := (mass_range _ D).1
    by_cases t : u = 0
    · refine ⟨completion D 0 P,inferInstance,replace_twice _ _ _ _,?_⟩
      rw [completion_mean]
      change mass D (marginal P) = 0 at t
      rw [t,mul_zero]
      linarith
    · have pos := lt_of_le_of_ne hu (Ne.symm t)
      let y : I := ⟨(x-lowerMean D P)/u,div_nonneg (sub_nonneg.mpr lo) hu,
        (div_le_one pos).mpr (by unfold u; linarith)⟩
      refine ⟨completion D y P,inferInstance,replace_twice _ _ _ _,?_⟩
      rw [completion_mean]
      change lowerMean D P + (x-lowerMean D P)/u*u = x
      rw [div_mul_cancel₀ _ t]
      ring

def blank (F : Measure ℕ) : Measure Case := F.map fun t => (t,0)
instance blank_prob (F : Measure ℕ) [IsProbabilityMeasure F] : IsProbabilityMeasure (blank F) :=
  ⟨by rw [blank,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩
@[simp] theorem blank_time (F : Measure ℕ) : marginal (blank F) = F := by
  rw [marginal,blank,Measure.map_map measurable_fst (measurable_of_countable _)]
  exact Measure.map_id

theorem blank_lower (D : Cap) (F : Measure ℕ) : lowerMean D (blank F) = 0 := by
  rw [lowerMean,blank,integral_map (measurable_of_countable _).aemeasurable
    (measurable_visible _).aestronglyMeasurable]
  simp [visibleY,outcome]

#print axioms identification

end
end FirstBatch.V
