import FirstBatch.IV.CLTInterpolated
import FirstBatch.IV.CLTEvaluation
import FirstBatch.IV.CLTJ1
import FirstBatch.IV.Wiener

/-! # IV §4. Functional central limit theorem on refining occupancy grids -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


/-- Concrete Brownian witness. Both the step process and the continuous
interpolant converge to the same law, for every qualifying grid sequence. -/
theorem proposition41_grid :
    ∃ μ v : ℝ, Absolute μ v ∧ StandardBrownian Wiener.law Wiener.path 1 ∧
      gridCLT Wiener.law Wiener.path μ v ∧
      ∀ (N M : ℕ → ℕ), Tendsto N atTop atTop → (∀ i, 0 < M i) →
        (∀ i, (N i)^3 ≤ M i) →
        PathLimit (Set.Icc 0 1) atTop (fun i => (law (M i) (N i)).toMeasure)
          (fun i => linearPath μ v (M i) (N i)) Wiener.law Wiener.path := by
  obtain ⟨μ,v,h⟩ := absolute_exist
  letI := Wiener.law_prob
  exact ⟨μ,v,h,Wiener.standard,grid_limit h Wiener.standard,
    fun _ _ hn hm hd => interpolated_limit h Wiener.standard hn hm hd⟩

#print axioms grid_limit
#print axioms interpolated_limit
#print axioms proposition41_grid


end
end FirstBatch.IV.Grid
