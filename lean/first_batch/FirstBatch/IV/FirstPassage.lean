import FirstBatch.IV.Asymptotics
import FirstBatch.IV.J1Transfer

/-! # Theorem 1.2 as a theorem from the forward statements in 1.1

The only probabilistic inputs concerning the adder are the forward J₁
limit and the endpoint moment convergence from Theorem 1.1. In particular
we do not assume a passage-time tail estimate or a strong law.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {b : ℕ} {μ σ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {B : Ω → Trajectory}

/-- A consequence of Theorem 1.1(2), on the actual product probability space. -/
lemma log_bounds_of_convergence
    (hm : MomentConvergence atTop (pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n 1) Q (fun ω => B ω 1)) :
    LogMomentBounds b μ σ := by
  intro p
  have ht := hm.2 p (Nat.cast_nonneg p)
  simp only [Real.rpow_natCast] at ht
  obtain ⟨C,hC,hb⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_pos_norm_le
  exact ⟨C,hC.le,fun n _ => (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using hb _ (Set.mem_range_self n))⟩

/-- Full list of conclusions (1.9)–(1.11), for a specified limiting
standard Brownian motion. -/
structure PassageLaw (hb : 0 < b) (μ σ : ℝ) (Q : Measure Ω) (B : Ω → Trajectory) : Prop where
  brownian : StandardBrownian Q B 1
  strong : ∀ᵐ ω ∂pointerLaw b,
    Tendsto (fun y => (passage (history ω) hb y : ℝ) / y^2) atTop (𝓝 (1/μ^2))
  process : J1Limit atTop (pointerLaw b)
    (fun y ω => levelPath (history ω) hb μ σ y) Q (fun ω => inverseLimit (B ω))
  moments : MomentConvergence atTop (pointerLaw b)
    (fun y ω => levelPath (history ω) hb μ σ y 1) Q (fun ω => inverseLimit (B ω) 1)
  expectation : Tendsto (fun y : ℝ =>
    ((∫ ω, (passage (history ω) hb y : ℝ) ∂pointerLaw b) - (y/μ)^2) /
      (y*Real.sqrt y)) atTop (𝓝 0)
  variance_limit : Tendsto (fun y : ℝ =>
    variance (fun ω : Sample b => (passage (history ω) hb y : ℝ)) (pointerLaw b)
      / (4*σ^2*y^3/μ^5)) atTop (𝓝 1)

lemma StandardBrownian.restrict (h : StandardBrownian Q B 2) :
    StandardBrownian Q B 1 := by
  have hs : Set.Icc (0:ℝ) 1 ⊆ Set.Icc 0 2 :=
    Set.Icc_subset_Icc le_rfl (by norm_num)
  refine ⟨h.start, h.paths.mono (fun _ hω => hω.mono hs),
    fun _ ht => h.coord _ (hs ht), ?_, ?_⟩
  · intro s t hs hst ht
    exact h.increments _ _ hs hst (ht.trans (by norm_num))
  · intro d u v h₁ h₂
    exact h.independent d u v (fun i =>
      ⟨(h₁ i).1, (h₁ i).2.1, (h₁ i).2.2.trans (by norm_num)⟩) h₂

lemma level_process (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hc : ∀ᵐ ω ∂Q, ContinuousOn (B ω) (Set.Icc 0 1))
    (h : PathLimit (Ω := fun _ : ℝ => Sample b) (Set.Icc 0 1) atTop
      (fun _ => pointerLaw b) (fun a ω => arrival (history ω) hb μ σ a)
      Q (fun ω => inverseLimit (B ω))) :
    J1Limit atTop (pointerLaw b) (fun y ω => levelPath (history ω) hb μ σ y)
      Q (fun ω => inverseLimit (B ω)) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 0] with y hy
    exact ae_of_all _ fun ω => levelPath_cadlag (history ω) hb μ σ hy
  · filter_upwards [hc] with ω hω
    exact cadlag_of_continuousOn (continuousOn_id.neg.mul hω)
  · intro E he
    have ha : Tendsto (fun y : ℝ => y/μ) atTop atTop := tendsto_id.atTop_div_const hμ
    apply (h.reindex ha E he.uniform).trans
    refine liminf_le_liminf ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    apply measure_mono
    intro ω hω
    change levelPath (history ω) hb μ σ y ∈ E
    rw [levelPath_eq _ _ hμ hσ hy]
    exact hω

lemma level_moments (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (h : MomentConvergence atTop (pointerLaw b)
      (fun a ω => arrival (history ω) hb μ σ a 1) Q (fun ω => B ω 1)) :
    MomentConvergence atTop (pointerLaw b)
      (fun y ω => levelPath (history ω) hb μ σ y 1) Q (fun ω => B ω 1) := by
  have ha : Tendsto (fun y : ℝ => y/μ) atTop atTop := tendsto_id.atTop_div_const hμ
  constructor
  · intro p
    apply ((h.1 p).comp ha).congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply,fun U : History b => levelPath_eq U hb hμ hσ hy]
  · intro r hr
    apply ((h.2 r hr).comp ha).congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply,fun U : History b => levelPath_eq U hb hμ hσ hy]

/-- Theorem 1.2, explicitly conditional on assertions (1) and (2) of Theorem
1.1, exactly as in Section 7. The proof also works from the weaker moment
input (6.11), as shown in `passage_moment_convergence`. -/
theorem theorem_1_2 [IsProbabilityMeasure Q]
    (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hB : StandardBrownian Q B 1)
    (hprocess : J1Limit atTop (pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n) Q (fun ω => sqrtLimit (B ω)))
    (hm : MomentConvergence atTop (pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n 1) Q (fun ω => B ω 1)) :
    PassageLaw hb μ σ Q (fun ω => doubleLimit (B ω)) := by
  have hu := hprocess.to_uniform (hB.paths.mono fun _ hω => sqrtLimit_continuous hω)
  have hp := mainPath_to_passage hb hμ hσ hB.paths hu
  have hbounds := log_bounds_of_convergence hm
  have hm' := passage_moment_convergence hb hμ hσ hbounds hB.paths
    hB.measurable_inverse_one hu
  obtain ⟨_, _, h₈⟩ := hbounds 8
  obtain ⟨he,hv⟩ := passage_statistics hb hμ hσ hB hm'
  exact ⟨hB.double.restrict,
    (passage_ae_of_eighth hb hσ hμ h₈).mono fun _ hω => hω.1,
    level_process hb hμ hσ hB.double.restrict.paths hp,
    level_moments (B := fun ω => inverseLimit (doubleLimit (B ω))) hb hμ hσ hm',he,hv⟩

end
end FirstBatch.IV
