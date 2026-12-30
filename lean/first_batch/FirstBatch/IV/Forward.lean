import FirstBatch.IV.JointLimit
import FirstBatch.IV.CLTJ1

/-! # The Ulam–Kac functional limit from the occupied-grid invariance principle -/

open MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section
open Grid Slot ClockGrid

variable {b : ℕ} {μ v : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {B : Ω → Trajectory}

variable {D : ℕ → FiniteLaw (State b)} {J : ℕ → FiniteLaw (Joint b)}

omit [IsProbabilityMeasure Q] in
lemma pullback_grid {P : ℕ → FiniteLaw Config} {A : ℕ → Config → Trajectory}
    (hh : PathLimit (Ω := fun _ : ℕ => Config) (Set.Icc 0 1) atTop (fun n => (P n).toMeasure) A Q B)
    (he : ∀ n, ∀ s : Set Config, (J n).toMeasure {z | z.fine ∈ s} = (P n).toMeasure s) :
    PathLimit (Ω := fun _ : ℕ => Joint b) (Set.Icc 0 1) atTop
      (fun n => (J n).toMeasure) (fun n z => A n z.fine) Q B := by
  apply hh.congr_law
  intro n E _
  exact (he n (A n ⁻¹' E)).symm

lemma sampled_grid (hb : 0 < b) (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    PathLimit (Ω := fun _ : ℕ => Config) (Set.Icc 0 1) atTop
      (fun n => (fineLaw b n).toMeasure) (fun n => input b n μ v) Q B := by
  unfold fineLaw input
  exact grid_limit h hB (horizon b) (mesh b) (horizon_tendsto hb) (mesh_pos b) (mesh_cube b)

lemma lift_input (hb : 0 < b) (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    (hc : ∀ n, Coupling n (rangeLimit b n) (D n) (J n)) :
    PathLimit (Ω := fun _ : ℕ => Joint b) (Set.Icc 0 1) atTop
      (fun n => (J n).toMeasure)
      (fun n z => input b n μ v z.fine) Q B := by
  exact pullback_grid (J := J) (P := fineLaw b) (A := fun n => input b n μ v)
    (sampled_grid hb h hB) (fun n => (hc n).grid_measure)

lemma joint_uniform (hb : 0 < b) (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    (hc : ∀ n, Coupling n (rangeLimit b n) (D n) (J n)) :
    PathLimit (Ω := fun _ : ℕ => Joint b) (Set.Icc 0 1) atTop
      (fun n => (J n).toMeasure)
      (fun n z => mainPath (path z.x) (drift b μ) (volatility b v) n)
      Q (fun ω => sqrtLimit (B ω)) := by
  apply (lift_input hb h hB hc).transfer (fun n => {z | ¬ good b n z}) (bad_tendsto hc hb)
  filter_upwards [hB.paths] with ω hω ε hε
  obtain ⟨δ,hd,hh⟩ := main_local hb h.strict.1 h.strict.2.2 hω hε
  refine ⟨δ,hd,?_⟩
  filter_upwards [hh] with n hn z hz
  exact hn z (not_not.mp hz)

/-- Uniform-open inequalities at the continuous square-clock Brownian limit.
The inputs are the specification of the universal grid rates and the definition
of standard Brownian motion. -/
theorem main_uniform (hb : 0 < b) (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    PathLimit (Ω := fun _ : ℕ => Sample b) (Set.Icc 0 1) atTop
      (fun _ => pointerLaw b)
      (fun n ω => mainPath (history ω) (drift b μ) (volatility b v) n)
      Q (fun ω => sqrtLimit (B ω)) := by
  choose D J hc using fun n => coupling_exists hb n (rangeLimit b n)
  exact (joint_uniform hb h hB hc).congr_law fun n _ he => (hc n).main_measure _ _ he

/-- The step process with the continuous centering in (1.4). -/
theorem main_J1 (hb : 0 < b) (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    J1Limit atTop (pointerLaw b)
      (fun n ω => mainPath (history ω) (drift b μ) (volatility b v) n)
      Q (fun ω => sqrtLimit (B ω)) :=
  path_to_j1 (main_uniform hb h hB)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => mainPath_cadlag ..)
    (hB.paths.mono fun _ hω => sqrtLimit_continuous hω)

end
end FirstBatch.IV
