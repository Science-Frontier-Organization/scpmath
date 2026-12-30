import FirstBatch.IV.CLTCutoff

/-! # IV §4.2. The open-set criterion for finite-dimensional convergence -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → FiniteLaw Config} {X : ℕ → Config → Vector d}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : Ω → Vector d}

lemma cutoff_le {U E : Set (Vector d)} {g : Vector d → ℝ}
    (hy : Measurable Y) (hu : IsOpen U)
    (a : Cutoff g) (p : Observed P X Q Y g)
    (h₁ : ∀ y ∈ U, g y = 1) (h₀ : ∀ y ∉ E, g y = 0) :
    Q (Y ⁻¹' U) ≤ liminf (fun i => (P i).toMeasure (X i ⁻¹' E)) atTop := by
  have h' := hu.measurableSet.preimage hy
  have hm : Q.real (Y ⁻¹' U) ≤ (∫ ω, g (Y ω) ∂Q) := by
    rw [← integral_indicator_one h']
    refine integral_mono ((integrable_const (1:ℝ)).indicator h') (a.integrable hy) ?_
    intro ω
    by_cases e : ω ∈ Y ⁻¹' U
    · dsimp only
      rw [Set.indicator_of_mem e]
      exact (h₁ _ e).symm.le
    · rw [Set.indicator_of_not_mem e]
      exact (a.range _).1
  have hi := ENNReal.ofReal_le_ofReal hm
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hi
  refine hi.trans ?_
  unfold Observed at p
  rw [← (ENNReal.tendsto_ofReal p).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards with i
  rw [FiniteLaw.toMeasure_apply]
  apply ENNReal.ofReal_le_ofReal
  apply FiniteLaw.avg_mono
  intro S _
  by_cases e : X i S ∈ E
  · simpa only [Set.mem_preimage,e,if_true] using (a.range (X i S)).2
  · simp only [Set.mem_preimage,e,if_false,h₀ _ e,le_refl]

lemma tensor_open (hy : Measurable Y)
    (ht : ∀ u : Fin d → ℝ → ℝ, (∀ i, Test (u i)) → Observed P X Q Y (tensor u))
    {E : Set (Vector d)} (he : IsOpen E) :
    Q (Y ⁻¹' E) ≤ liminf (fun i => (P i).toMeasure (X i ⁻¹' E)) atTop := by
  choose U b ho hmem hb h₁ h₀ using local_tensor he
  obtain ⟨T,hc,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  letI : Countable T := hc.to_subtype
  let V (I : Finset T) := ⋃ j ∈ I, U j.val
  have hm : Monotone (fun I => Y ⁻¹' V I) := by
    intro I J hIJ ω hω
    obtain ⟨j,hj,hu⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨j,hIJ hj,hu⟩
  have hsub : Y ⁻¹' E ⊆ ⋃ I, Y ⁻¹' V I := by
    intro ω hω
    have hw : Y ω ∈ ⋃ x ∈ T, U x := by
      rw [hcover]
      exact Set.mem_iUnion.mpr ⟨⟨Y ω,hω⟩,hmem _⟩
    obtain ⟨x,hx,hU⟩ := Set.mem_iUnion₂.mp hw
    let j : T := ⟨x,hx⟩
    exact Set.mem_iUnion.mpr ⟨{j},Set.mem_iUnion₂.mpr ⟨j,mem_singleton_self j,hU⟩⟩
  refine (measure_mono hsub).trans ?_
  rw [hm.measure_iUnion]
  apply iSup_le
  intro I
  obtain ⟨g,a,p,u,z⟩ := union_cutoff hy ht (fun j : T => U j.val) (fun j : T => b j.val)
    (fun j => hb j.val) (fun j => h₁ j.val) (fun j => h₀ j.val) I
  have hV : IsOpen (V I) := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j.val
  refine cutoff_le hy hV a p.1 ?_ z
  intro y hy'
  obtain ⟨j,hj,hyj⟩ := Set.mem_iUnion₂.mp hy'
  exact u _ hj _ hyj

/-- Portmanteau lower bound for all finite sets of isolated disjoint increments. -/
theorem pieces_limit {μ v : ℝ} {B : Ω → Trajectory} {M N : ℕ → ℕ}
    {s t : Vector d} (a : Absolute μ v) (h : StandardBrownian Q B 1)
    (hn : Tendsto N atTop atTop) (hM : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i)
    (hs : Inside s t) (hj : Separated s t) {E : Set (Vector d)} (he : IsOpen E) :
    Q ((fun ω => diffVec s t (B ω)) ⁻¹' E) ≤
      liminf (fun i => (law (M i) (N i)).toMeasure (pieces μ v (M i) (N i) s t ⁻¹' E)) atTop :=
  tensor_open (measurable_pi_lambda _ (diff_measurable h hs))
    (fun _ hf => tensor_limit a h hn hM hd hs hj hf) he


end
end FirstBatch.IV.Grid
