import FirstBatch.V.RetryMinimax

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped unitInterval
variable {B δ : ℝ}

theorem meas_succeeds {g : α → Band} (h : Measurable g) (y r : ℝ) :
    MeasurableSet {w | succeeds y r (g w)} :=
  ((measurableSet_le h.fst measurable_const).inter
    (measurableSet_le measurable_const h.snd)).inter
    (measurableSet_le (h.snd.sub h.fst) measurable_const)

theorem executable_band (D : Cap) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    Measurable (reportedBand D B δ) ∧ (∀ w, valid (reportedBand D B δ w)) ∧
    ∃ p : Adaptive D B (hpEstimate D B δ),
      ∀ w v, seeds w v → (∀ i, matchAt w v i (p.clock ⌊B⌋₊ w i)) →
        reportedBand D B δ v = reportedBand D B δ w := by
  let J := jointPlan D hb hd hs
  refine ⟨(final_meas D B hd hs).comp meas_grid,fun _ => final_valid ..,
    J.1.execute,fun w v e h => ?_⟩
  refine J.2 w v e (J.1.pass _ _ ?_)
  intro i
  have g := h i
  change matchAt w v i (J.1.serial ⌊B⌋₊ w i) at g
  rwa [J.1.finished] at g

/-- The interval and its length bound hold together on the original
single stream of fresh cases. No extra data for estimating the lengths. -/
theorem theorem22_path (P : Measure Case) [IsProbabilityMeasure P] (D : Cap)
    (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    1-δ ≤ (dataLaw P).real {w | succeeds (target P) (bound D B δ (marginal P))
      (reportedBand D B δ w)} := by
  have e := push_prob (grid_law (experiment P)) (meas_succeeds (final_meas D B hd hs)
    (target P) (bound D B δ (marginal P)))
  exact (theorem22 P D hb hd hs).trans_eq e.symm

namespace Retry

theorem interval81 (ν : Measure I) [IsProbabilityMeasure ν] (P : Measure Latent)
    [IsProbabilityMeasure P] (h : propensities P = ν)
    (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    1-δ ≤ (experiment geoKernel P).real
      {w | succeeds (mean P) (2662411 * retryRate (B/confidenceLog δ) ν)
        (reportedBand none B δ (observe w))} := by
  let Q := induced geoKernel P
  have e := push_prob (observe_law geoKernel P)
    (meas_succeeds (executable_band none hb hd hs).1 (target Q) (bound none B δ (marginal Q)))
  refine ((theorem22_path Q none hb hd hs).trans_eq e.symm).trans (measureReal_mono ?_)
  intro w hw
  change succeeds (target (induced geoKernel P))
    (bound none B δ (marginal (induced geoKernel P))) (reportedBand none B δ (observe w)) at hw
  rw [induced_mean,mixture ν P h] at hw
  exact ⟨hw.1,hw.2.trans (length_upper hb hd hs)⟩

#print axioms executable_band
#print axioms theorem22_path
#print axioms interval81
end Retry

end
end FirstBatch.V
