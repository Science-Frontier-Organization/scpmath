import FirstBatch.IV.CLTUniform
import FirstBatch.IV.Skorokhod

/-! # IV §4.3. Right and left limits, and the J₁ open-set criterion -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {ι Γ Ω : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {l : Filter ι} {P : Measure Γ} {X : ι → Γ → Trajectory}
    {Q : Measure Ω} {Y : Ω → Trajectory}

theorem path_to_j1 (h : PathLimit (Ω := fun _ : ι => Γ) (Set.Icc 0 1) l (fun _ => P) X Q Y)
    (hx : ∀ᶠ i in l, ∀ᵐ ω ∂P, CadlagOnUnit (X i ω))
    (hy : ∀ᵐ ω ∂Q, ContinuousOn (Y ω) (Set.Icc 0 1)) : J1Limit l P X Q Y :=
  ⟨hx,hy.mono fun _ hω => cadlag_of_continuousOn hω,fun E he => h E he.uniform⟩

lemma mesh_right (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ x in 𝓝[≥] t, meshTime n x = meshTime n t := by
  have hh : Continuous (fun x : ℝ => n*x) := by fun_prop
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((hh.tendsto t).eventually (gt_mem_nhds (Nat.lt_floor_add_one ((n:ℝ)*t))))] with x hx hx'
  have h₁ := mesh_mono n (show t ≤ x from hx)
  have h₂ : meshTime n x < meshTime n t + 1 := by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) (ht.trans hx))).mpr
    simpa [meshTime] using hx'
  exact le_antisymm (Nat.le_of_lt_succ h₂) h₁

lemma unitPath_cadlag (μ v : ℝ) (M n : ℕ) (S : Config) : CadlagOnUnit (unitPath μ v M n S) := by
  constructor
  · intro t ht
    have e : unitPath μ v M n S =ᶠ[𝓝[≥] t] fun _ => unitPath μ v M n S t := by
      filter_upwards [mesh_right n ht.1] with x hx
      rw [unitPath_eq,unitPath_eq,hx]
    exact tendsto_const_nhds.congr' e.symm
  · let f := fun t => pre M (meshTime n t) S
    let g := fun t => (meshTime n t:ℝ)
    have hf : Monotone f := by
      intro s t h
      exact logPacks_mono _ (inter_subset_inter (Subset.refl S) (window_mono le_rfl
        (Nat.mul_le_mul_right M (mesh_mono n h))))
    have hg : Monotone g := fun _ _ h => Nat.cast_le.mpr (mesh_mono n h)
    intro t _
    exact ⟨_, ((hf.tendsto_leftLim t).sub ((hg.tendsto_leftLim t).const_mul μ)).div_const _⟩

theorem grid_j1 {μ v : ℝ} [IsProbabilityMeasure Q]
    (h : Absolute μ v) (hB : StandardBrownian Q Y 1)
    {N M : ℕ → ℕ} (hn : Tendsto N atTop atTop) (hm : ∀ i, 0 < M i)
    (hd : ∀ i, (N i)^3 ≤ M i) :
    (∀ i S, CadlagOnUnit (unitPath μ v (M i) (N i) S)) ∧
    (∀ᵐ ω ∂Q, CadlagOnUnit (Y ω)) ∧
    (∀ E, J1Open E → Q (Y ⁻¹' E) ≤ liminf (fun i =>
      (law (M i) (N i)).toMeasure (unitPath μ v (M i) (N i) ⁻¹' E)) atTop) :=
  ⟨fun _ _ => unitPath_cadlag .., hB.paths.mono (fun _ hω => cadlag_of_continuousOn hω),
    fun E he => grid_limit h hB N M hn hm hd E he.uniform⟩


end
end FirstBatch.IV.Grid
