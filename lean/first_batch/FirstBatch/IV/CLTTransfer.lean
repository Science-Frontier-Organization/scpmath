import FirstBatch.IV.CLTCrossing

/-! # IV §4.3. Passing from fixed partitions to the uniform path topology -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


def innerSet (E : Set Trajectory) (r : ℝ) : Set Trajectory :=
  {f | ∃ δ > r, ∀ g, NearOn interval g f δ → g ∈ E}

lemma inner_open (E : Set Trajectory) (r : ℝ) : UniformOpen interval (innerSet E r) := by
  intro f hf
  obtain ⟨δ,hδ,p⟩ := hf
  refine ⟨(δ-r)/2,by linarith,?_⟩
  intro g h
  exact ⟨(δ+r)/2,by linarith,fun u hu => p u ((hu.trans h).mono (by linarith))⟩

lemma inner_antitone (E : Set Trajectory) : Antitone (innerSet E) := by
  rintro r s h f ⟨δ,hδ,p⟩
  exact ⟨δ,h.trans_lt hδ,p⟩

lemma steps_open {d : ℕ} (hd : 0 < d) {E : Set Trajectory} (he : UniformOpen interval E) :
    IsOpen ((steps (d := d)) ⁻¹' E) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨δ,hδ,p⟩ := he _ hx
  exact ⟨δ/d,by positivity,fun _ h => p _ (steps_close hd hδ (Metric.mem_ball.mp h))⟩

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {B : Ω → Trajectory}
    {Γ : Type*} [MeasurableSpace Γ] {P : ℕ → Measure Γ}
    {X : ℕ → Γ → Trajectory} {Z : ℕ → ℕ → Γ → Trajectory}

lemma step_transfer_aux (h : ∀ d, 0 < d →
    PathLimit interval atTop P (Z d) Q (fun ω => sampled d (B ω)))
    {r C : ℝ} (hb : ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop,
      P i {S | ¬ NearOn interval (X i S) (Z d i S) r} ≤ ENNReal.ofReal (C/d))
    (E : Set Trajectory) {G : Set Ω} (k : ℕ)
    (hg : ∀ ω ∈ G, ∀ d ≥ k, sampled d (B ω) ∈ innerSet E r) :
    Q G ≤ liminf (fun i => P i (X i ⁻¹' E)) atTop := by
  let v := liminf (fun i => P i (X i ⁻¹' E)) atTop
  have he : Tendsto (fun d : ℕ => v + ENNReal.ofReal (C / d)) atTop (𝓝 v) := by
    simpa using (ENNReal.tendsto_ofReal
      (tendsto_const_div_atTop_nhds_zero_nat C)).const_add v
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop k] with d hd hdk
  have sub : G ⊆ (fun ω => sampled d (B ω)) ⁻¹' innerSet E r :=
    fun ω hω => hg ω hω d hdk
  refine (measure_mono sub).trans ((h d hd _ (inner_open E r)).trans ?_)
  unfold v
  rw [← liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [hb d hd] with i hi
  let bad := {S | ¬ NearOn interval (X i S) (Z d i S) r}
  have hsub : Z d i ⁻¹' innerSet E r ⊆ X i ⁻¹' E ∪ bad := by
    intro S hS
    by_cases c : NearOn interval (X i S) (Z d i S) r
    · obtain ⟨δ,hδ,p⟩ := hS
      exact Or.inl (p _ (c.mono hδ.le))
    · exact Or.inr c
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hi))

/-- Portmanteau via an increasing family of eroded open sets. The radius is
held fixed in the limit over d, then sent to zero. -/
theorem step_transfer (hc : ∀ᵐ ω ∂Q, B ω 0 = 0 ∧ ContinuousOn (B ω) interval)
    (h : ∀ d, 0 < d → PathLimit interval atTop P (Z d) Q (fun ω => sampled d (B ω)))
    (hb : ∀ r > 0, ∃ C : ℝ, ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop,
      P i {S | ¬ NearOn interval (X i S) (Z d i S) r} ≤ ENNReal.ofReal (C/d)) :
    PathLimit interval atTop P X Q B := by
  intro E he
  let r (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hpos (k : ℕ) : 0 < r k := by unfold r; positivity
  have hm : Antitone r := by
    intro k j hkj
    unfold r
    gcongr
  let G (k : ℕ) := {ω | ∀ d ≥ k, sampled d (B ω) ∈ innerSet E (r k)}
  have hG : Monotone G := by
    intro k j hkj ω hω d hd
    exact inner_antitone E (hm hkj) (hω d (hkj.trans hd))
  have cover : B ⁻¹' E ≤ᵐ[Q] ⋃ k, G k := by
    filter_upwards [hc] with ω hω hE
    obtain ⟨ε,hε,p⟩ := he _ hE
    have small : Tendsto r atTop (𝓝 0) := by
      simpa [r,Function.comp_def] using
        (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      ((small.eventually (gt_mem_nhds (half_pos hε))).and (sampled_tends hω.1 hω.2 (half_pos hε)))
    refine Set.mem_iUnion.mpr ⟨k,?_⟩
    intro d hd
    refine ⟨ε/2,(hk k le_rfl).1,fun g hg => p _ ?_⟩
    exact (hg.trans (hk d hd).2).mono (by linarith)
  refine (measure_mono_ae cover).trans ?_
  rw [hG.measure_iUnion]
  apply iSup_le
  intro k
  obtain ⟨C,hC⟩ := hb (r k) (hpos k)
  exact step_transfer_aux h hC E k (fun _ hω => hω)


end
end FirstBatch.IV.Grid
