import FirstBatch.V.RetryTrials
import FirstBatch.V.RetryMinimax

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

private theorem from_positive {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ k, μ {k+1} = ν {k+1}) : μ = ν := by
  have e : μ {0}ᶜ = ν {0}ᶜ := by
    let s := ({0} : Set ℕ)ᶜ
    have k (m : Measure ℕ) : m s = ∑' a : s, m {a.val} :=
      (tsum_measure_preimage_singleton (μ:=m) (f:=id) (Set.to_countable s)
        (fun y _ => measurableSet_singleton y)).symm
    rw [k μ,k ν]
    apply tsum_congr
    rintro ⟨_|j,b⟩
    · exact (b rfl).elim
    · exact h j
  apply Measure.ext_of_singleton
  rintro (_|k)
  · have c (m : Measure ℕ) [IsProbabilityMeasure m] : m {0} = 1 - m {0}ᶜ := by
      simpa using measure_compl (measurableSet_singleton (0:ℕ)).compl (measure_ne_top m _)
    rw [c μ,c ν,e]
  · exact h k

/-- The geometric conditional law is realized by literal independent
Bernoulli attempts. No fresh latent response is drawn on a retry. -/
theorem first_law (q : I) : MeasurePreserving (firstTime q) randomTape (geo q) := by
  have m : Measurable (firstTime q) := meas_first.comp (measurable_const.prodMk measurable_id)
  haveI : IsProbabilityMeasure (randomTape.map (firstTime q)) :=
    ⟨by rw [Measure.map_apply m MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine ⟨m,from_positive fun k => ?_⟩
  rw [Measure.map_apply m (measurableSet_singleton _)]
  exact first_time_mass q k

def simulate (s : Latent × Tape) : Record := (s.1,firstTime s.1.1 s.2)
theorem meas_simulate : Measurable simulate :=
  measurable_fst.prodMk (meas_first.comp (measurable_fst.fst.prodMk measurable_snd))

variable (P : Measure Latent) [IsProbabilityMeasure P]

theorem simulate_law :
    MeasurePreserving simulate (P.prod randomTape) (joint geoKernel P) := by
  refine ⟨meas_simulate,?_⟩
  ext s hs
  rw [Measure.map_apply meas_simulate hs,Measure.prod_apply (meas_simulate hs),
    Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  change randomTape ((firstTime x.1) ⁻¹' (Prod.mk x ⁻¹' s)) = geo x.1 (Prod.mk x ⁻¹' s)
  rw [←Measure.map_apply (first_law x.1).measurable (Set.to_countable _).measurableSet,
    (first_law x.1).map_eq]

theorem retry_path_law : MeasurePreserving
    (stream (Prod.map simulate (id : I → I)))
    (iid ((P.prod randomTape).prod volume)) (experiment geoKernel P) :=
  stream_law ((simulate_law P).prod (MeasurePreserving.id _))

#print axioms retry_path_law

end Retry

end
end FirstBatch.V
