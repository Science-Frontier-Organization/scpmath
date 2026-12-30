import FirstBatch.V.RetrySimulation
import FirstBatch.V.Grid

/-! # Reindexing the independent seeds in the retry experiment

The latent variables, outcomes, and first success times remain unchanged.
The one uniform seed per unit becomes a full independent tape per unit.
-/

namespace FirstBatch.V.Retry.After
open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ENNReal
noncomputable section

abbrev Draw := Record × Tape
abbrev Space := ℕ → Draw
abbrev law (P : Measure Latent) [IsProbabilityMeasure P] :=
  iid ((joint geoKernel P).prod randomTape)

def expand (w : History) (i : ℕ) : Draw :=
  ((w i).1, grid (fun j => (w j).2) i)

theorem expand_record (w : History) (i : ℕ) : (expand w i).1 = (w i).1 := rfl

theorem expand_seed {w v : History} (e : ∀ i, (w i).2 = (v i).2) (i : ℕ) :
    (expand w i).2 = (expand v i).2 := by
  funext j
  exact e (Nat.pair i j)

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Zipping two independent streams is an iid stream of independent pairs. -/
def zip : ((ℕ → α) × (ℕ → β)) ≃ᵐ (ℕ → α × β) where
  toFun w i := (w.1 i,w.2 i)
  invFun w := (fun i => (w i).1,fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun := (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst).prodMk
    (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd)

theorem zip_law (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasurePreserving zip ((iid μ).prod (iid ν)) (iid (μ.prod ν)) := by
  refine ⟨zip.measurable,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  let U (i : ℕ) := if i ∈ s then t i else Set.univ
  have m (i) : MeasurableSet (U i) := by
    unfold U
    split_ifs with h
    · exact ht i h
    · exact MeasurableSet.univ
  let G (i : ℕ) (x : α) := ν (Prod.mk x ⁻¹' U i)
  have mg : ∀ i, Measurable (G i) := fun i => measurable_measure_prodMk_left (m i)
  let X (i : ℕ) (w : ℕ → α) := G i (w i)
  have d : iIndepFun X (iid μ) := (FirstBatch.V.indep μ).comp G mg
  have z := zip.measurable (MeasurableSet.pi s.countable_toSet ht)
  rw [Measure.map_apply zip.measurable (MeasurableSet.pi s.countable_toSet ht),
    Measure.prod_apply z]
  calc
    _ = ∫⁻ w, ∏ i ∈ s, X i w ∂iid μ := by
      apply lintegral_congr
      intro w
      change iid ν (Set.pi (↑s) (fun i => Prod.mk (w i) ⁻¹' t i)) = _
      rw [iid,Measure.infinitePi_pi _ (fun i hi => measurable_prodMk_left (ht i hi))]
      exact prod_congr rfl fun i hi => by simp [X,G,U,hi]
    _ = ∏ i ∈ s, ∫⁻ w, X i w ∂iid μ :=
      lintegral_prod_eq_prod_lintegral_of_indepFun s X d fun i =>
        (mg i).comp (measurable_pi_apply i)
    _ = _ := by
      refine prod_congr rfl fun i hi => ?_
      change (∫⁻ w, G i (w i) ∂iid μ) = (μ.prod ν) (t i)
      rw [←lintegral_map (mg i) (measurable_pi_apply i),(coord μ i).map_eq,
        Measure.prod_apply (ht i hi)]
      simp only [G,U,if_pos hi]

end

theorem expand_law (P : Measure Latent) [IsProbabilityMeasure P] :
    MeasurePreserving expand (experiment geoKernel P) (law P) := by
  have h := (zip_law (joint geoKernel P) randomTape).comp
    (((MeasurePreserving.id (iid (joint geoKernel P))).prod (grid_law (volume : Measure I))).comp
      (MeasurePreserving.symm zip (zip_law (joint geoKernel P) (volume : Measure I))))
  exact h

end
end FirstBatch.V.Retry.After
