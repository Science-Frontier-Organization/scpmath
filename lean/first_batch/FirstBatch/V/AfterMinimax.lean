import FirstBatch.V.AfterPolicy
import FirstBatch.V.BandPath

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval Classical ENNReal
namespace Retry.After


/-! Theorem 8.1 when every paid attempt, even a post-success attempt,
provides a success or failure indicator. -/

def adaptive (B : ℝ) := {f | Nonempty (Strategy B f)}

def uniformRMS (ν : Measure I) (f : Space → ℝ) (r : ℝ) :=
  ∀ (P : Measure Latent) [IsProbabilityMeasure P], propensities P = ν →
    Quadratic (law P) (mean P) r f

def uniformHP (ν : Measure I) (f : Space → ℝ) (r δ : ℝ) :=
  ∀ (P : Measure Latent) [IsProbabilityMeasure P], propensities P = ν →
    Accurate (law P) (mean P) r δ f

def rootRisk (ν : Measure I) (B : ℝ) := best (adaptive B) (uniformRMS ν)
def hpRisk (ν : Measure I) (B δ : ℝ) := best (adaptive B) (fun f r => uniformHP ν f r δ)

variable (ν : Measure I) {B δ : ℝ}

theorem rms_upper (hb : 0 < B) :
    uniformRMS ν (estimate none B ∘ observed) (5*rate B (geoMix ν) + mass none (geoMix ν)) :=
  by
    intro P _ e
    change Quadratic (law P) (mean P) _ ((estimate none B ∘ observe) ∘ history)
    exact quadratic_push (f := estimate none B ∘ observe) (history_law P)
      ((estimate_meas none B).comp meas_observe) (Retry.rms_uniform ν hb P e)

theorem hp_upper (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    uniformHP ν (hpEstimate none B δ ∘ observed) (bound none B δ (geoMix ν)/2) δ :=
  by
    intro P _ e
    change Accurate (law P) (mean P) _ δ ((hpEstimate none B δ ∘ observe) ∘ history)
    exact within_push (f := hpEstimate none B δ ∘ observe) (history_law P)
      ((hpPlan none hb hd hs).output.comp meas_observe) (Retry.hp_uniform ν hb hd hs P e)

variable [IsProbabilityMeasure ν]

theorem rms_bounds (hb : 0 < B) :
    retryRate B ν/128 ≤ rootRisk ν B ∧
    rootRisk ν B ≤ 5 * rate B (geoMix ν) + mass none (geoMix ν) := by
  have hr := (rate_range (geoMix ν) B).1
  have hm := (mass_range (geoMix ν) none).1
  have u : (estimate none B ∘ observed) ∈ adaptive B := ⟨lift (rmsPlan none hb).execute⟩
  apply best_bounds u (by positivity) (rms_upper ν hb)
  rintro f ⟨a⟩ r h g
  have v := a.oracle.eq812 hb h (a.works ν hb.le)
    (fun P _ e => quadratic_push (expand_law P) a.measurable (g P e))
  have q : √(10:ℝ) ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
  linarith [mul_le_mul_of_nonneg_right q h]

theorem hp_bounds (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    retryRate (B/confidenceLog δ) ν/32 ≤ hpRisk ν B δ ∧
    hpRisk ν B δ ≤ bound none B δ (geoMix ν)/2 := by
  have hr := (rate_range (geoMix ν) (B/confidenceLog δ)).1
  have hm := (mass_range (geoMix ν) none).1
  have u : (hpEstimate none B δ ∘ observed) ∈ adaptive B :=
    ⟨lift (hpPlan none hb hd hs).execute⟩
  apply best_bounds u (by unfold bound; positivity) (hp_upper ν hb hd hs)
  rintro f ⟨a⟩ r _ g
  exact a.oracle.eq811 hb hd hs (a.works ν hb.le)
    (fun P _ e => within_push (expand_law P) a.measurable (g P e))

theorem theorem81 (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    retryRate B ν/128 ≤ rootRisk ν B ∧ rootRisk ν B ≤ 6*retryRate B ν ∧
    retryRate (B/confidenceLog δ) ν/32 ≤ hpRisk ν B δ ∧
    hpRisk ν B δ ≤ 2662411 * retryRate (B/confidenceLog δ) ν/2 := by
  have r := rms_bounds ν hb
  have p := hp_bounds ν hb hd hs
  refine ⟨r.1,r.2.trans ?_,p.1,p.2.trans (div_le_div_of_nonneg_right
    (length_upper hb hd hs) (by norm_num))⟩
  rw [geo_mass]
  linarith [(geo_comparison ν hb).2,retryRate_atom ν B]

theorem interval81 (P : Measure Latent) [IsProbabilityMeasure P] (e : propensities P = ν)
    (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    1-δ ≤ (law P).real {w | succeeds (mean P) (2662411 * retryRate (B/confidenceLog δ) ν)
      (reportedBand none B δ (observed w))} := by
  have m := meas_succeeds ((executable_band none hb hd hs).1.comp meas_observe)
    (mean P) (2662411*retryRate (B/confidenceLog δ) ν)
  exact (Retry.interval81 ν P e hb hd hs).trans_eq (push_prob (history_law P) m).symm

#print axioms theorem81
#print axioms interval81

end Retry.After

end
end FirstBatch.V
