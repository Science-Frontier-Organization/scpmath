import FirstBatch.IV.CLTTransfer

/-! # IV Proposition 4.1 for the refining occupancy grid -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {B : Ω → Trajectory} {μ v : ℝ} {N M : ℕ → ℕ}

set_option maxHeartbeats 1200000 in
lemma mesh_limit_fixed (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    (hn : Tendsto N atTop atTop) (hm : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i)
    (d : ℕ) (hpos : 0 < d) :
    PathLimit interval atTop (fun i => (law (M i) (N i)).toMeasure)
      (fun i => meshSteps μ v (M i) (N i) d) Q (fun ω => sampled d (B ω)) := by
  intro E he
  have hq := pieces_limit h hB hn hm hd (uniform_inside d) (uniform_separated d) (steps_open hpos he)
  simp only [Set.preimage_preimage,Function.comp_def] at hq
  exact hq

/-- Functional CLT on each sequence of refining grids, with changing
sample spaces allowed in the open-set criterion. The only information
about the candidate limiting process is its Brownian law and continuity. -/
theorem grid_limit (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    gridCLT Q B μ v := by
  intro N M hn hm hd
  refine step_transfer (hB.start.and hB.paths) (mesh_limit_fixed h hB hn hm hd) ?_
  intro r hr
  obtain ⟨C,_,hc⟩ := coarse_error h hr
  refine ⟨C+1,fun d hp => ?_⟩
  have small := (div_sqrt_limit (d*129/(r/2*Real.sqrt v))).comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop d),
    small.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/d))] with i hi hi'
  have he := hc (M i) (N i) d (hm i) (hd i) hp hi
  have ha := ENNReal.ofReal_le_ofReal (he.trans
    ((add_le_add le_rfl hi'.le).trans_eq (add_div C 1 (d:ℝ)).symm))
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at ha

/-- No grid parameter occurs in the choice of the two rate constants. -/
theorem exists_grid_limit :
    ∃ μ v, Absolute μ v ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
        {B : Ω → Trajectory}, StandardBrownian Q B 1 → gridCLT Q B μ v := by
  obtain ⟨μ,v,h⟩ := absolute_exist
  exact ⟨μ,v,h,fun hb => grid_limit h hb⟩


end
end FirstBatch.IV.Grid
