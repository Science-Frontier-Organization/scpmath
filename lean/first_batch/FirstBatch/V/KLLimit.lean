import FirstBatch.V.ExactKL

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real Topology
open scoped Classical
variable {μ : Measure α} {d : Tilt μ}
namespace Selection
variable (s : Selection d)

variable [IsProbabilityMeasure μ]

theorem earlier {r : Selection d} (hs : s.Stops)
    (sub : ∀ᵐ w ∂iid μ, r.seen w ⊆ s.seen w) : r.Stops := by
  obtain ⟨T,t,h⟩ := hs
  refine ⟨T,t,?_⟩
  filter_upwards [h,sub] with w hw e
  refine ⟨hw.1.subset e,fun n => le_trans ?_ (hw.2 n)⟩
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨a,e b⟩

omit [IsProbabilityMeasure μ] in
theorem smaller_tally {r : Selection d} {w : ℕ → α}
    (m : (s.seen w).Finite) (sub : r.seen w ⊆ s.seen w) (hk : ∀ x, 0 ≤ d.K x) :
    r.tally d.K w ≤ s.tally d.K w := by
  rw [tally,tally,dif_pos m,dif_pos (m.subset sub)]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi =>
    m.mem_toFinset.mpr (sub ((m.subset sub).mem_toFinset.mp hi))) (fun _ _ _ => hk _)

/-- Increasing records, including paid-time prefixes. The terminal
set is finite almost surely but can have unbounded cardinality and indices. -/
theorem entropy_limit (hs : s.Stops) (hk : ∀ x, 0 ≤ d.K x)
    (r : ℕ → Selection d)
    (sub : ∀ n, ∀ᵐ w ∂iid μ, (r n).seen w ⊆ s.seen w)
    (reach : ∀ᵐ w ∂iid μ, ∀ i ∈ s.seen w, ∀ᶠ n in atTop, i ∈ (r n).seen w) :
    Tendsto (fun n => (r n).relEntropy) atTop (𝓝 s.relEntropy) := by
  have a (n) := s.earlier hs (sub n)
  simp_rw [s.exact_chain hs hk,fun n => (r n).exact_chain (a n) hk]
  have t := (s.tally_convergence hs d.testK).1
  have b (n) := ((r n).tally_convergence (a n) d.testK).1
  obtain ⟨_,_,h⟩ := hs
  refine tendsto_integral_of_dominated_convergence (s.tally d.K)
    (fun n => (b n).aestronglyMeasurable) t ?_ ?_
  · intro n
    filter_upwards [h,sub n] with w hw e
    rw [Real.norm_eq_abs,abs_of_nonneg ((r n).tally_nonneg hk w)]
    exact s.smaller_tally hw.1 e hk
  · filter_upwards [h,reach,ae_all_iff.mpr sub] with w hw m e
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw.1.eventually_all.mpr m] with n hn
    have k : (r n).seen w = s.seen w := Set.Subset.antisymm (e n) (fun i hi => hn i hi)
    simp only [tally,k]

#print axioms entropy_limit
end Selection

end
end FirstBatch.V
