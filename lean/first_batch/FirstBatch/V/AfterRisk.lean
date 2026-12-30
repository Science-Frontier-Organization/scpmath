import FirstBatch.V.AfterMinimax
import FirstBatch.V.RiskFormula

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval Classical ENNReal
namespace Retry.After

variable {ν : Measure I} [IsProbabilityMeasure ν] {B δ : ℝ}

abbrev populationData {ν : Measure I} (p : populations ν) :=
  @law p.val p.property.1

theorem rms_order (hb : 0 < B) :
    ENNReal.ofReal (rootRisk ν B) =
      ⨅ f ∈ adaptive B, ⨆ P : populations ν, rootLoss (populationData P) (mean P.val) f := by
  have hr := (rate_range (geoMix ν) B).1
  have hm := (mass_range (geoMix ν) none).1
  apply best_risk_eq (C:=uniformRMS ν)
  · exact ⟨5*rate B (geoMix ν)+mass none (geoMix ν),by positivity,_,
      ⟨lift (rmsPlan none hb).execute⟩,rms_upper ν hb⟩
  intro f _ r h
  rw [iSup_le_iff]
  constructor
  · intro g P
    letI := P.property.1
    exact (quadratic_iff _ _ _ h).mp (g _ P.property.2)
  · intro g P i e
    exact (quadratic_iff _ _ _ h).mpr (g ⟨P,i,e⟩)

theorem hp_order (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    ENNReal.ofReal (hpRisk ν B δ) =
      ⨅ f ∈ adaptive B, ⨅ r : ℝ, ⨅ _ : 0 ≤ r, ⨅ _ :
        (⨆ P : populations ν, failProb (populationData P) (mean P.val) r f) ≤ ENNReal.ofReal δ,
          ENNReal.ofReal r := by
  have hr := (rate_range (geoMix ν) (B/confidenceLog δ)).1
  have hm := (mass_range (geoMix ν) none).1
  apply best_fail_eq (C:=fun f r => uniformHP ν f r δ)
  · exact ⟨bound none B δ (geoMix ν)/2,by unfold bound; positivity,_,
      ⟨lift (hpPlan none hb hd hs).execute⟩,hp_upper ν hb hd hs⟩
  rintro f ⟨a⟩ r
  rw [iSup_le_iff]
  constructor
  · intro g P
    letI := P.property.1
    exact (accurate_iff _ _ _ a.measurable hd.le).mp (g _ P.property.2)
  · intro g P i e
    exact (accurate_iff _ _ _ a.measurable hd.le).mpr (g ⟨P,i,e⟩)

#print axioms rms_order
#print axioms hp_order

end Retry.After

end
end FirstBatch.V
