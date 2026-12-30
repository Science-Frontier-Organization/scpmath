import FirstBatch.V.AfterOracle
import FirstBatch.V.AfterOrders
import FirstBatch.V.AppendixA
import FirstBatch.V.AuditRange
import FirstBatch.V.AuditSynthetic
import FirstBatch.V.FixedPatience
import FirstBatch.V.GeoSummary
import FirstBatch.V.Heavy
import FirstBatch.V.Million
import FirstBatch.V.ObservableOutput
import FirstBatch.V.RetrySimulation
import FirstBatch.V.ReviewBias
import FirstBatch.V.ReviewBranch
import FirstBatch.V.ReviewFiltration
import FirstBatch.V.ReviewGlobal
import FirstBatch.V.ReviewGroups
import FirstBatch.V.ReviewMedian
import FirstBatch.V.ReviewNaive
import FirstBatch.V.ReviewPaid
import FirstBatch.V.ReviewRenewalMoments
import FirstBatch.V.ReviewRetry
import FirstBatch.V.ReviewStopped
import FirstBatch.V.ReviewTail
import FirstBatch.V.ReviewTesting
import FirstBatch.V.RiskFormula
import FirstBatch.V.Transcript
import FirstBatch.V.Truncation
import FirstBatch.V.VisibleLaw
import FirstBatch.V.RealThresholds
import FirstBatch.V.DetailsBand
import FirstBatch.V.DetailsTrials
import FirstBatch.V.DetailsPeek

/-! # Paper V. Minimax Mean Estimation under Unknown and Informative Observation Costs

Theorems on the unit-time adaptive experiment. For the stronger
expected-cost oracle versions see theorem21 and Retry.theorem81.
Retry.After.theorem81 allows additional paid success indicators after
the first reveal. Retry.After.packet_law verifies the trial law.
-/

namespace FirstBatch.V
open MeasureTheory Real
open scoped unitInterval
noncomputable section

variable (B : ℕ) (D : Cap) (δ : ℝ)

/-- (2.3), (2.4). The policy class itself is independent of F. -/
theorem minimax (F : Measure ℕ) [IsProbabilityMeasure F]
    (hb : 1 ≤ B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    benchmark F D B / 130 ≤ rootRisk F (adaptive D B) ∧
    rootRisk F (adaptive D B) ≤ 5 * benchmark F D B ∧
    benchmark F D (B/confidenceLog δ) / 130 ≤ hpRisk F (adaptive D B) δ ∧
    hpRisk F (adaptive D B) δ ≤ 1331205 * benchmark F D (B/confidenceLog δ) :=
  theorem21 (adaptive_class F D (Nat.cast_nonneg B)) (by exact_mod_cast hb) hd hs

/-- (2.9). The exact same pair of endpoints is read out on every
population, and the midpoint belongs to the adaptive class. -/
theorem confidence (hb : 1 ≤ B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    Measurable (reportedBand D B δ) ∧ (∀ w, valid (reportedBand D B δ w)) ∧
    (∃ p : Adaptive D B (hpEstimate D B δ),
      ∀ w v, seeds w v → (∀ i, matchAt w v i (p.clock B w i)) →
        reportedBand D B δ v = reportedBand D B δ w) ∧
    ∀ (P : Measure Case) [IsProbabilityMeasure P],
      1-δ ≤ (dataLaw P).real {w | succeeds (target P)
        (2662410 * benchmark (marginal P) D (B/confidenceLog δ)) (reportedBand D B δ w)} := by
  have e : 0 < (B:ℝ) := by exact_mod_cast hb
  obtain ⟨m,r,p,h⟩ := executable_band D e hd hs
  simp only [Nat.floor_natCast] at h
  refine ⟨m,r,⟨p,h⟩,fun P _ => ?_⟩
  refine (theorem22_path P D e hd hs).trans (measureReal_mono ?_)
  intro w hw
  refine ⟨hw.1,hw.2.trans ?_⟩
  unfold bound benchmark
  linarith [(mass_range (marginal P) D).1]

/-- (8.2), (8.3), and the retry confidence interval on the same stream. -/
theorem geometric_retries (ν : Measure I) [IsProbabilityMeasure ν]
    (hb : 1 ≤ B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    retryRate B ν/128 ≤ Retry.rootRisk ν (Retry.adaptive B) ∧
    Retry.rootRisk ν (Retry.adaptive B) ≤ 6*retryRate B ν ∧
    retryRate (B/confidenceLog δ) ν/32 ≤ Retry.hpRisk ν (Retry.adaptive B) δ ∧
    Retry.hpRisk ν (Retry.adaptive B) δ ≤ 2662411*retryRate (B/confidenceLog δ) ν/2 ∧
    ∀ (P : Measure Retry.Latent) [IsProbabilityMeasure P], Retry.propensities P = ν →
      1-δ ≤ (Retry.experiment geoKernel P).real
        {w | succeeds (Retry.mean P) (2662411*retryRate (B/confidenceLog δ) ν)
          (reportedBand none B δ (Retry.observe w))} := by
  have e : 0 < (B:ℝ) := by exact_mod_cast hb
  obtain ⟨a,b,c,d⟩ := Retry.theorem81 (Retry.adaptive_class ν e.le) e hd hs
  exact ⟨a,b,c,d,fun P _ h => Retry.interval81 ν P h e hd hs⟩

#print axioms minimax
#print axioms Online.policy_iff
#print axioms Online.confidence_tape
#print axioms Online.estimate_tape
#print axioms confidence
#print axioms geometric_retries
#print axioms Retry.After.packet_law
#print axioms Retry.After.theorem81
#print axioms Retry.After.interval81
#print axioms Retry.After.table81
#print axioms lemma51
#print axioms eq27
#print axioms eq28
#print axioms Audit.reported_range

end
end FirstBatch.V
