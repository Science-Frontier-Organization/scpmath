import FirstBatch.IV.CLTPoissonDiagonal
import FirstBatch.IV.CLTPoissonPath
import FirstBatch.IV.RasterLimit
import FirstBatch.IV.Occupancy

/-! # IV §4. The exact integer observations of the Poisson process -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Cloud}
    {Q : Measure Γ} [IsProbabilityMeasure Q] {B : Γ → Trajectory}
    {μ v : ℝ} {m n : ℕ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma match_integer {ω : Ω} (h : ω ∉ mismatch A m n) (μ v : ℝ)
    {t : ℝ} (ht : t ∈ interval) :
    unitPath μ v m n (raster m n (A n ω)) t = integerY A μ v n ω t := by
  have e : profile m n (raster m n (A n ω)) = genuine A n ω := not_ne_iff.mp h
  have q : pre m (meshTime n t) (raster m n (A n ω)) = F A ω (meshTime n t) :=
    congrFun e ⟨meshTime n t,Nat.lt_succ_of_le (mesh_le _ ht.2)⟩
  rw [unitPath_eq,prefixValue,q,integerY]

/-- Rasterization is an exact change of law at each horizon. -/
theorem Process.raster_limit (p : Process P A volume)
    (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    {M : ℕ → ℕ} (hm : ∀ n, 0 < M n) (hd : ∀ n, n^3 ≤ M n) :
    PathLimit interval atTop (fun _ : ℕ => P)
      (fun n ω => unitPath μ v (M n) n (raster (M n) n (A n ω))) Q B := by
  have hc := grid_limit h hB id M tendsto_id hm hd
  apply hc.congr_law
  intro n E _
  change (Grid.law (M n) n).toMeasure (unitPath μ v (M n) n ⁻¹' E) = _
  rw [← p.raster_law (hm n) n,Measure.map_apply (p.raster_measurable (hm n) n)
    MeasurableSpace.measurableSet_top]
  rfl

/-- No a priori convergence of the Poisson process is required. -/
theorem Process.integer_limit (p : Process P A volume)
    (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    PathLimit interval atTop (fun _ : ℕ => P) (integerY A μ v) Q B := by
  obtain ⟨M,hm,hd,_,hz⟩ := diagonal_mesh (fun _ hp => p.raster_measurable hp)
    p.raster_integers
  apply (p.raster_limit h hB hm hd).transfer (fun n => mismatch A (M n) n) hz
  filter_upwards with ω
  intro ε he
  refine ⟨ε,he,Eventually.of_forall fun n x hx q t ht => ?_⟩
  rw [← match_integer hx μ v ht]
  exact q t ht


end
end FirstBatch.IV.Poisson
