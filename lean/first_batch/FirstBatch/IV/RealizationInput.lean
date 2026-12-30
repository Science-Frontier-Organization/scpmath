import FirstBatch.IV.BorelLimit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal FirstBatch.IV.Poisson

namespace FirstBatch.IV.Realization
noncomputable section

variable {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : Ω → Sample b} {μ σ v : ℝ} {ι : Type*} {l : Filter ι}
  {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} {B : Γ → Trajectory}

/-- The assumptions on the draws in (1.2) on an arbitrary probability space.
Slot (i,j) is the j-th draw for the update from i to i+1. -/
structure Pointers (P : Measure Ω) (U : Ω → Sample b) : Prop where
  coord : ∀ p, Measurable fun ω => U ω p
  independent : iIndepFun (β := fun p : ℕ × Fin b => Fin (p.1+1)) (fun p ω => U ω p) P
  uniform : ∀ (p : ℕ × Fin b) (k : Fin (p.1+1)),
    P {ω | U ω p = k} = ((p.1 : ℝ≥0∞)+1)⁻¹

theorem product_pointers (b : ℕ) : Pointers (pointerLaw b) id :=
  ⟨fun p => measurable_pi_apply p, pointers_independent b, pointer_uniform⟩

lemma Pointers.slot (h : Pointers P U) (p : ℕ × Fin b) :
    P.map (fun ω => U ω p) = slotMeasure p := by
  apply Measure.ext_iff_singleton.mpr
  intro k
  rw [Measure.map_apply (h.coord p) (measurableSet_singleton _)]
  change P {ω | U ω p = k} = _
  rw [h.uniform, slotMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  simp

/-- Independence determines the joint law, even on spaces carrying other randomness. -/
theorem Pointers.preserves (h : Pointers P U) : MeasurePreserving U P (pointerLaw b) := by
  have m : Measurable U := measurable_pi_lambda _ h.coord
  refine ⟨m, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply m (MeasurableSet.pi s.finite_toSet.countable ht)]
  have e : U ⁻¹' (Set.pi (s : Set (ℕ × Fin b)) t) =
      ⋂ p ∈ s, (fun ω => U ω p) ⁻¹' t p := by
    ext ω
    simp [Set.mem_pi]
  rw [e, iIndepFun_iff_measure_inter_preimage_eq_mul.mp h.independent s ht]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← h.slot p, Measure.map_apply (h.coord p) (ht p hp)]

/-- The countable family of a.s. recursions identifies the entire trajectory
on one event of probability one. -/
theorem adder_unique {X : ℕ → Ω → ℕ}
    (start : ∀ᵐ ω ∂P, X 0 ω = 1)
    (step : ∀ i, ∀ᵐ ω ∂P,
      X (i+1) ω = X i ω + ∑ j : Fin b, X (U ω (i,j)).val ω) :
    ∀ᵐ ω ∂P, ∀ n, X n ω = adder (history (U ω)) n := by
  filter_upwards [start, ae_all_iff.mpr step] with ω h0 h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using h0
    | succ i =>
      rw [h i, adder_succ, ih i (Nat.lt_succ_self i)]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => ih _ (U ω (i,j)).isLt)

end
end FirstBatch.IV.Realization
