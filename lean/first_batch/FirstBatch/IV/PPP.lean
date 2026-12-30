import FirstBatch.IV.PPPWindow

/-! # Construction of a Poisson process on the upper triangle

In addition to the avoidance probabilities defining `Process`, the same
sample space realizes the Poisson count distribution on every measurable
subregion and the joint product law on disjoint families of subregions. -/

namespace FirstBatch.IV.Poisson
open MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

theorem process_exists_full {ρ : Measure Plane} (hρ : Intensity ρ) :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (A : ℕ → Ω → Cloud),
      IsProbabilityMeasure P ∧ Process P A ρ ∧
      (∀ N (D : Set Plane), MeasurableSet D → D ⊆ triangle N →
        Measurable (fun ω => countIn D (A N ω)) ∧
        P.map (fun ω => countIn D (A N ω)) = poissonMeasure (ρ D).toNNReal) ∧
      (∀ N k (D : Fin k → Set Plane), (∀ i, MeasurableSet (D i)) →
        (∀ i, D i ⊆ triangle N) → Pairwise (fun i j => Disjoint (D i) (D j)) →
        P.map (fun ω i => countIn (D i) (A N ω)) =
          Measure.pi (fun i => poissonMeasure (ρ (D i)).toNNReal)) := by
  let S : PPP.Source := ⟨ρ,hρ⟩
  exact ⟨PPP.Sample,inferInstance,PPP.sampleLaw S,PPP.cloud,PPP.sample_prob _,PPP.process _,
    fun N _ mD hD => ⟨PPP.count_measurable mD N,PPP.count_law S mD hD⟩,
    fun _ _ _ mD hD hd => PPP.counts_law S mD hD hd⟩

end
end FirstBatch.IV.Poisson
