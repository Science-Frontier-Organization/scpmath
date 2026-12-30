import FirstBatch.IV.CLTPoissonSpace
import FirstBatch.IV.Sampling
import FirstBatch.IV.Brownian

/-! # Linear interpolation of the logarithmic process on the deterministic knots -/

open MeasureTheory Filter Topology
open scoped Classical FirstBatch.IV.Poisson

namespace FirstBatch.IV
noncomputable section

variable {b n k : ℕ} {μ σ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {B : Ω → Trajectory}

def logLine (U : History b) (μ σ : ℝ) (n : ℕ) :=
  Grid.interpolate n (mainPath U μ σ n)

lemma logLine_continuous (U : History b) (μ σ : ℝ) (n : ℕ) : Continuous (logLine U μ σ n) :=
  Grid.continuous_interpolate ..

lemma logLine_knot (U : History b) (μ σ : ℝ) (hn : 0 < n) (hk : k ≤ n) :
    logLine U μ σ n ((k:ℝ)/n) = (L U k - μ*Real.sqrt k)/(σ*fourthRoot n) := by
  change logLine U μ σ n (Grid.knot n k) = _
  rw [logLine,Grid.interpolate_knot hn _ hk,mainPath,Grid.knot,
    mul_div_cancel₀ _ (by positivity),Nat.floor_natCast]

lemma measurable_main (b n : ℕ) (μ σ t : ℝ) :
    Measurable (fun ω : Sample b => mainPath (history ω) μ σ n t) :=
  ((measurable_L b _).sub_const _).div_const _

lemma measurable_line (b n : ℕ) (μ σ t : ℝ) :
    Measurable (fun ω : Sample b => logLine (history ω) μ σ n t) := by
  unfold logLine Grid.interpolate
  exact (measurable_main _ _ _ _ _).add (Finset.measurable_sum _ fun i _ =>
    ((measurable_main _ _ _ _ _).sub (measurable_main _ _ _ _ _)).const_mul _)

omit [IsProbabilityMeasure Q] in
lemma StandardBrownian.sqrt_coord (hB : StandardBrownian Q B 1)
    (t : ℝ) (ht : t ∈ Grid.interval) : Measurable (fun ω => sqrtLimit (B ω) t) :=
  hB.coord _ ⟨Real.sqrt_nonneg _,by simpa using Real.sqrt_le_sqrt ht.2⟩

omit [IsProbabilityMeasure Q] in
lemma StandardBrownian.sqrt_paths (hB : StandardBrownian Q B 1) :
    ∀ᵐ ω ∂Q, ContinuousOn (sqrtLimit (B ω)) Grid.interval :=
  hB.paths.mono fun _ hω => sqrtLimit_continuous hω

omit [IsProbabilityMeasure Q] in
theorem logLine_limit (hB : StandardBrownian Q B 1)
    (h : PathLimit (Ω := fun _ : ℕ => Sample b) Grid.interval atTop (fun _ => pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n) Q (fun ω => sqrtLimit (B ω))) :
    PathLimit (Ω := fun _ : ℕ => Sample b) Grid.interval atTop (fun _ => pointerLaw b)
      (fun n ω => logLine (history ω) μ σ n) Q (fun ω => sqrtLimit (B ω)) := by
  apply h.transfer_all
  filter_upwards [hB.sqrt_paths] with ω hω ε hε
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [Grid.interpolate_close hω hε] with n hn z
  exact hn _

def lineLaw (b n : ℕ) (μ σ : ℝ) :=
  Poisson.pathLaw (pointerLaw b)
    (Poisson.pack_aemeasurable (X := fun ω => logLine (history ω) μ σ n)
      (Eventually.of_forall fun _ => (logLine_continuous ..).continuousOn)
      (fun t _ => (measurable_line b n μ σ t).aemeasurable))

def sqrtLaw (hB : StandardBrownian Q B 1) :=
  Poisson.pathLaw Q (Poisson.pack_aemeasurable hB.sqrt_paths
    (fun t ht => (hB.sqrt_coord t ht).aemeasurable))

theorem logLine_weak (hB : StandardBrownian Q B 1)
    (h : PathLimit (Ω := fun _ : ℕ => Sample b) Grid.interval atTop (fun _ => pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n) Q (fun ω => sqrtLimit (B ω))) :
    Tendsto (fun n => lineLaw b n μ σ) atTop (𝓝 (sqrtLaw hB)) :=
  Poisson.weak_path (logLine_limit hB h)
    (fun _ => Eventually.of_forall fun _ => (logLine_continuous ..).continuousOn)
    (fun n t _ => (measurable_line b n μ σ t).aemeasurable) hB.sqrt_paths
    (fun t ht => (hB.sqrt_coord t ht).aemeasurable)

end
end FirstBatch.IV
