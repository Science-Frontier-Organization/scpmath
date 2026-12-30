import FirstBatch.IV.PPPTest

/-! # A simple Poisson process in every finite triangular window -/

namespace FirstBatch.IV.Poisson
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal
noncomputable section

namespace PPP
variable (S : Source) {N : ℕ} {D : Set Plane}

theorem count_law (mD : MeasurableSet D) (hD : D ⊆ triangle N) :
    (sampleLaw S).map (fun ω => countIn D (cloud N ω)) = poissonMeasure (S.μ D).toNNReal := by
  have mf := (count_measurable mD N).aemeasurable (μ := sampleLaw S)
  haveI := isProbabilityMeasure_map mf
  apply poisson_of_pgf
  intro z hz
  rw [integral_map mf (measurable_of_countable _).aestronglyMeasurable,count_pgf S mD hD hz]
  have he : ((S.μ D).toNNReal:ℂ) = (S.μ.real D:ℂ) :=
    congrArg Complex.ofReal (ENNReal.coe_toNNReal_eq_toReal _)
  rw [he]

theorem count_probability (mD : MeasurableSet D) (hD : D ⊆ triangle N) (k : ℕ) :
    sampleLaw S {ω | countIn D (cloud N ω) = k} =
      ENNReal.ofReal (Real.exp (-(S.μ.real D)) * (S.μ.real D)^k / (k.factorial:ℝ)) := by
  have he := congrArg (fun μ : Measure ℕ => μ {k}) (count_law S mD hD)
  dsimp only at he
  rw [Measure.map_apply (count_measurable mD N) (measurableSet_singleton k),
    poisson_singleton,poissonPMFReal,ENNReal.coe_toNNReal_eq_toReal] at he
  exact he

theorem avoidance (mD : MeasurableSet D) (hD : D ⊆ triangle N) :
    sampleLaw S {ω | avoids (cloud N ω) D} = ENNReal.ofReal (Real.exp (-(S.μ D).toReal)) := by
  simp_rw [avoids_count_zero]
  simpa [Measure.real] using count_probability S mD hD 0

theorem process : Process (sampleLaw S) cloud S.μ where
  valid := ae_of_all _ cloud_valid
  consistent := ae_of_all _ cloud_consistent
  distinct := ae_of_all _ cloud_separated
  clear := cloud_clear S
  measurable N _ h _ := avoids_measurable h N
  void _ _ mD hD := avoidance S mD hD

end PPP

theorem process_exists_of_intensity {ρ : Measure Plane} (hρ : Intensity ρ) :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (A : ℕ → Ω → Cloud),
      IsProbabilityMeasure P ∧ Process P A ρ :=
  ⟨PPP.Sample,inferInstance,PPP.sampleLaw ⟨ρ,hρ⟩,PPP.cloud,PPP.sample_prob _,PPP.process _⟩

lemma intensity_volume : Intensity volume := by
  refine ⟨le_rfl,?_⟩
  rw [two_smul]
  intro D
  rw [Measure.add_apply]
  exact le_add_self

theorem process_exists :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (A : ℕ → Ω → Cloud),
      IsProbabilityMeasure P ∧ Process P A volume :=
  process_exists_of_intensity intensity_volume

end
end FirstBatch.IV.Poisson
