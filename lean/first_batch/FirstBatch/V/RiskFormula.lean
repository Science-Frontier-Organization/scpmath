import FirstBatch.V.RiskOrder

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped unitInterval ENNReal

variable {F : Measure ℕ} [IsProbabilityMeasure F] {D : Cap} {B δ : ℝ}
    {A : Set (Path → ℝ)}

abbrev populations (F : Measure ℕ) := {P : Measure Case // Compatible F P}

abbrev populationData {F : Measure ℕ} (p : populations F) :=
  @dataLaw p.val p.property.1

/-- Equation (2.1) with the supremum inside the infimum. -/
theorem eq21 (cls : Between F D B A) (hb : 0 < B) :
    ENNReal.ofReal (rootRisk F A) =
      ⨅ f ∈ A, ⨆ P : populations F, rootLoss (populationData P) (target P.val) f := by
  have hr := (rate_range F B).1
  have hm := (mass_range F D).1
  apply best_risk_eq (C:=UniformRMS F)
  · exact ⟨5*rate B F+mass D F,by positivity,_,cls.upper _ (rmsPlan D hb),rms_uniform F D hb⟩
  intro f _ r h
  rw [iSup_le_iff]
  constructor
  · intro g P
    letI := P.property.1
    exact (quadratic_iff _ _ _ h).mp (g _ P.property.2)
  · intro g P i e
    exact (quadratic_iff _ _ _ h).mpr (g ⟨P,i,e⟩)

/-- Equation (2.2). In particular all compatible populations use
a single estimate and a single radius. -/
theorem eq22 (cls : Between F D B A) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    ENNReal.ofReal (hpRisk F A δ) =
      ⨅ f ∈ A, ⨅ r : ℝ, ⨅ _ : 0 ≤ r, ⨅ _ :
        (⨆ P : populations F, failProb (populationData P) (target P.val) r f) ≤ ENNReal.ofReal δ,
          ENNReal.ofReal r := by
  have hr := (rate_range F (B/confidenceLog δ)).1
  have hm := (mass_range F D).1
  apply best_fail_eq (C:=fun f r => UniformHP F f r δ)
  · exact ⟨bound D B δ F/2,by unfold bound; positivity,_,
      cls.upper _ (hpPlan D hb hd hs),hp_uniform F D hb hd hs⟩
  intro f hf r
  obtain ⟨a,_⟩ := cls.lower f hf
  rw [iSup_le_iff]
  constructor
  · intro g P
    letI := P.property.1
    exact (accurate_iff _ _ _ a.measurable hd.le).mp (g _ P.property.2)
  · intro g P i e
    exact (accurate_iff _ _ _ a.measurable hd.le).mpr (g ⟨P,i,e⟩)

namespace Retry

variable {ν : Measure I} [IsProbabilityMeasure ν] {G : Set (History → ℝ)}
abbrev populations (ν : Measure I) :=
  {P : Measure Latent // IsProbabilityMeasure P ∧ propensities P = ν}

abbrev populationData {ν : Measure I} (p : populations ν) :=
  @experiment geoKernel geo_markov p.val p.property.1

theorem rms_order (cls : Between ν B G) (hb : 0 < B) :
    ENNReal.ofReal (rootRisk ν G) =
      ⨅ f ∈ G, ⨆ P : populations ν, rootLoss (populationData P) (mean P.val) f := by
  have hr := (rate_range (geoMix ν) B).1
  have hm := (mass_range (geoMix ν) none).1
  apply best_risk_eq (C:=UniformRMS ν)
  · exact ⟨5*rate B (geoMix ν)+mass none (geoMix ν),by positivity,_,
      cls.upper _ (rmsPlan none hb),rms_uniform ν hb⟩
  intro f _ r h
  rw [iSup_le_iff]
  constructor
  · intro g P
    letI := P.property.1
    exact (quadratic_iff _ _ _ h).mp (g _ P.property.2)
  · intro g P i e
    exact (quadratic_iff _ _ _ h).mpr (g ⟨P,i,e⟩)

theorem hp_order (cls : Between ν B G) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    ENNReal.ofReal (hpRisk ν G δ) =
      ⨅ f ∈ G, ⨅ r : ℝ, ⨅ _ : 0 ≤ r, ⨅ _ :
        (⨆ P : populations ν, failProb (populationData P) (mean P.val) r f) ≤ ENNReal.ofReal δ,
          ENNReal.ofReal r := by
  have hr := (rate_range (geoMix ν) (B/confidenceLog δ)).1
  have hm := (mass_range (geoMix ν) none).1
  apply best_fail_eq (C:=fun f r => UniformHP ν f r δ)
  · exact ⟨bound none B δ (geoMix ν)/2,by unfold bound; positivity,_,
      cls.upper _ (hpPlan none hb hd hs),hp_uniform ν hb hd hs⟩
  intro f hf r
  obtain ⟨a,_⟩ := cls.lower hf
  rw [iSup_le_iff]
  constructor
  · intro g P
    letI := P.property.1
    exact (accurate_iff _ _ _ a.output hd.le).mp (g _ P.property.2)
  · intro g P i e
    exact (accurate_iff _ _ _ a.output hd.le).mpr (g ⟨P,i,e⟩)

end Retry

#print axioms eq21
#print axioms eq22
#print axioms Retry.rms_order
#print axioms Retry.hp_order

end
end FirstBatch.V
