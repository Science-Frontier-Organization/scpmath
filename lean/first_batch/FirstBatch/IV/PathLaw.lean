import FirstBatch.IV.InverseContinuity
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Process laws and a varying-map transfer argument

We use the open-set Portmanteau inequalities for the uniform topology on
restrictions to a compact time interval. The spaces supporting the coupled
variables are allowed to vary with the scale. Since measures in Lean act
on arbitrary sets via outer measure, the comparison lemma does not need
measurability of a path supremum. For actual weak convergence the laws and
the path functions must in addition be measurable.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical

namespace FirstBatch.IV
noncomputable section

abbrev Trajectory := ℝ → ℝ

def UniformOpen (S : Set ℝ) (E : Set Trajectory) : Prop :=
  ∀ f ∈ E, ∃ δ > 0, ∀ g, NearOn S g f δ → g ∈ E

variable {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']

/-- Unbundled open-set criterion, also usable in the presence of couplings
on different spaces. -/
def PathLimit (S : Set ℝ) (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → Trajectory) (Q : Measure Ω') (Y : Ω' → Trajectory) : Prop :=
  ∀ E : Set Trajectory, UniformOpen S E →
    Q (Y ⁻¹' E) ≤ liminf (fun i => P i (X i ⁻¹' E)) l

variable {S T : Set ℝ} {P : ∀ i, Measure (Ω i)} {X Z : ∀ i, Ω i → Trajectory}
    {Q : Measure Ω'} {Y W : Ω' → Trajectory}

lemma PathLimit.reindex {l : Filter ι} {κ : Type*} {l' : Filter κ}
    {u : κ → ι} (h : PathLimit S l P X Q Y) (hu : Tendsto u l' l) :
    PathLimit (Ω := fun k => Ω (u k)) S l' (fun k => P (u k)) (fun k => X (u k)) Q Y := by
  intro E he
  exact (h E he).trans (liminf_le_liminf_of_le hu)

lemma PathLimit.congr_law {l : Filter ι} (h : PathLimit S l P X Q Y)
    {Γ : ι → Type*} [∀ i, MeasurableSpace (Γ i)] {P' : ∀ i, Measure (Γ i)}
    {X' : ∀ i, Γ i → Trajectory}
    (h' : ∀ i, ∀ E : Set Trajectory, UniformOpen S E →
      P i (X i ⁻¹' E) = P' i (X' i ⁻¹' E)) :
    PathLimit S l P' X' Q Y := by
  intro E he
  simp_rw [← fun i => h' i E he]
  exact h E he

/-- Varying-map theorem with a vanishing exceptional set. Local continuity
is only needed at the limiting random paths. -/
theorem PathLimit.transfer [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
    [(atTop : Filter ι).IsCountablyGenerated] [(atTop : Filter ι).NeBot]
    (h : PathLimit S atTop P X Q Y)
    (bad : ∀ i, Set (Ω i)) (hb : Tendsto (fun i => P i (bad i)) atTop (𝓝 0))
    (hl : ∀ᵐ ω' ∂Q, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in atTop,
       ∀ ω ∉ bad i, NearOn S (X i ω) (Y ω') δ → NearOn T (Z i ω) (W ω') ε) :
    PathLimit T atTop P Z Q W := by
  intro E he
  let G : ι → Set Trajectory := fun n =>
    {f | ∃ δ > 0, ∀ i ≥ n, ∀ ω ∉ bad i, NearOn S (X i ω) f δ → Z i ω ∈ E}
  have hg : Monotone G := by
    intro n m hnm f hf
    obtain ⟨δ,hd,hf⟩ := hf
    exact ⟨δ,hd, fun i hi => hf i (hnm.trans hi)⟩
  have ho (n : ι) : UniformOpen S (G n) := by
    intro f hf
    obtain ⟨δ,hd,hf⟩ := hf
    refine ⟨δ/2, half_pos hd, ?_⟩
    intro g hgf
    refine ⟨δ/2, half_pos hd, ?_⟩
    intro i hi ω hω hw
    exact hf i hi ω hω ((hw.trans hgf).mono (by linarith))
  have hs : W ⁻¹' E ≤ᵐ[Q] ⋃ n, Y ⁻¹' G n := by
    filter_upwards [hl] with ω hω hmem
    obtain ⟨ε,hε,hE⟩ := he _ hmem
    obtain ⟨δ,hd,hu⟩ := hω ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp hu
    exact Set.mem_iUnion.mpr ⟨n, δ, hd, fun i hi w hw hx => hE _ (hn i hi w hw hx)⟩
  have hm : Monotone fun n => Y ⁻¹' G n :=
    fun _ _ hn => Set.preimage_mono (hg hn)
  refine (measure_mono_ae hs).trans ?_
  rw [hm.measure_iUnion]
  apply iSup_le
  intro n
  apply (h (G n) (ho n)).trans
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [← liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop n,
    hb.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ε from ENNReal.coe_pos.mpr hε))] with i hi hi'
  have hi'' : X i ⁻¹' G n ⊆ (Z i ⁻¹' E) ∪ bad i := by
    intro ω hω
    obtain ⟨δ,hd,hx⟩ := hω
    by_cases hw : ω ∈ bad i
    · exact Or.inr hw
    · exact Or.inl (hx i hi ω hw (fun t _ => by simpa using hd))
  exact (measure_mono hi'').trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hi'.le))

theorem PathLimit.transfer_all [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
    [(atTop : Filter ι).IsCountablyGenerated] [(atTop : Filter ι).NeBot]
    (h : PathLimit S atTop P X Q Y)
    (hl : ∀ᵐ ω' ∂Q, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in atTop,
       ∀ ω, NearOn S (X i ω) (Y ω') δ → NearOn T (Z i ω) (W ω') ε) :
    PathLimit T atTop P Z Q W := by
  refine h.transfer (fun _ => ∅) (by simp) ?_
  simpa using hl

/-- The passage process limit from the forward process on the square clock,
including the random-time evaluation. -/
theorem passage_path_limit {b : ℕ} (hb : 0 < b) {μ σ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ)
    {Γ : Type*} [MeasurableSpace Γ] {P₀ : Measure Γ} {U : Γ → History b}
    (hc : ∀ᵐ ω ∂Q, ContinuousOn (Y ω) (Set.Icc 0 2))
    (h : PathLimit (Ω := fun _ : ℝ => Γ) (Set.Icc 0 2) atTop (fun _ => P₀)
      (fun a ω => forward (U ω) μ σ a) Q Y) :
    PathLimit (Ω := fun _ : ℝ => Γ) (Set.Icc 0 1) atTop (fun _ => P₀)
      (fun a ω => arrival (U ω) hb μ σ a) Q (fun ω => inverseLimit (Y ω)) := by
  apply h.transfer_all
  filter_upwards [hc] with ω hω ε hε
  obtain ⟨δ,hd,hm⟩ := inverse_local hb hμ hσ hω hε
  exact ⟨δ,hd, hm.mono fun _ ha z => ha (U z)⟩

end
end FirstBatch.IV
