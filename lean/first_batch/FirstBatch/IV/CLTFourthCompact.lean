import FirstBatch.IV.CLTFourthDyadic

/-! # IV §4.3. A compact family in the supremum metric by finite covers -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

namespace Tight
open Wiener

lemma compact_tube {M : ℝ} (hM : 0 ≤ M) : IsCompact (closure (tube M)) := by
  refine isCompact_of_totallyBounded_isClosed
    (TotallyBounded.closure (Metric.totallyBounded_of_finite_discretization ?_)) isClosed_closure
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  have hd : Tendsto (fun n : ℕ => 10*M*decay^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one decay_pos.le decay_lt).const_mul (10*M)
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds hp)).exists
  change 10*M*decay^n < ε/4 at hn
  obtain ⟨D,_,hD,hcov⟩ := (isCompact_Icc (a := -(11*M)) (b := 11*M)).finite_cover_balls hp
  letI := hD.fintype
  have hex (f : ↥(tube M)) (i : Fin (2^n+1)) : ∃ z : ↥D,
      dist (f.val (time n i.val (Nat.le_of_lt_succ i.isLt))) (z:ℝ) < ε/4 := by
    have h := hcov (abs_le.mp (bound hM f.property (time n i.val (Nat.le_of_lt_succ i.isLt))))
    obtain ⟨z,hz,hh⟩ := Set.mem_iUnion₂.mp h
    exact ⟨⟨z,hz⟩,hh⟩
  choose encode henc using hex
  refine ⟨Fin (2^n+1) → ↥D,inferInstance,encode,?_⟩
  intro f g e
  rw [ContinuousMap.dist_lt_iff hε]
  intro t
  let i : Fin (2^n+1) := ⟨cell n t,Nat.lt_succ_of_le (cell_le n t)⟩
  have hf : dist (f.val (floorTime n t)) (encode f i : ℝ) < ε/4 := henc f i
  have hg : dist (g.val (floorTime n t)) (encode g i : ℝ) < ε/4 := henc g i
  rw [e] at hf
  have near (x : ↥(tube M)) (hx : dist (x.val (floorTime n t)) (encode g i : ℝ) < ε/4) :
      dist (x.val t) (encode g i : ℝ) < ε/2 := by
    refine (dist_triangle _ (x.val (floorTime n t)) _).trans_lt ?_
    rw [dist_comm]
    exact (add_lt_add ((tail_bound hM x.property n t).trans_lt hn) hx).trans_eq (by ring)
  exact (dist_triangle_right _ _ (encode g i : ℝ)).trans_lt
    ((add_lt_add (near f hf) (near g hg)).trans_eq (add_halves _))

end Tight

end
end FirstBatch.IV.Poisson
