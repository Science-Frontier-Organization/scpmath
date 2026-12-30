import FirstBatch.IV.CLTUniform

/-! # IV equations (4.12), (4.17), (4.30). Evaluating paths and taking differences -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {d : ℕ} {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {Q : Measure Ω} {B : Ω → Trajectory} {P : ℕ → Measure Γ} {X : ℕ → Γ → Trajectory}

lemma eval_open {t : ℝ} (ht : t ∈ interval) {E : Set ℝ} (he : IsOpen E) :
    UniformOpen interval {f | f t ∈ E} := by
  intro f hf
  obtain ⟨δ,hδ,q⟩ := Metric.isOpen_iff.mp he (f t) hf
  exact ⟨δ,hδ,fun g hg => q (Metric.mem_ball.mpr (by
    rw [Real.dist_eq]; exact hg _ ht))⟩

lemma eval_vector_open {u : Vector d} (hu : ∀ i, u i ∈ interval)
    {E : Set (Vector d)} (he : IsOpen E) :
    UniformOpen interval {f | (fun i => f (u i)) ∈ E} := by
  intro f hf
  obtain ⟨δ,hδ,q⟩ := Metric.isOpen_iff.mp he (fun i => f (u i)) hf
  refine ⟨δ,hδ,fun g hg => q (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr ?_))⟩
  intro i
  rw [Real.dist_eq]
  exact hg _ (hu i)

lemma increments_open {s t : Vector d} (hs : Inside s t) {E : Set (Vector d)} (he : IsOpen E) :
    UniformOpen interval (diffVec s t ⁻¹' E) := by
  intro f hf
  obtain ⟨δ,hδ,q⟩ := Metric.isOpen_iff.mp he (diffVec s t f) hf
  refine ⟨δ/2,half_pos hδ,fun g hg => q (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr ?_))⟩
  intro i
  obtain ⟨a,b,c⟩ := hs i
  have h₁ := hg (t i) ⟨a.trans b.le,c⟩
  have h₂ := hg (s i) ⟨a,b.le.trans c⟩
  rw [Real.dist_eq,diffVec,diffVec,sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves _))

lemma moving_limit (h : PathLimit interval atTop P X Q B)
    (hc : ∀ᵐ ω ∂Q, ContinuousOn (B ω) interval) {u : ℕ → ℝ} {t : ℝ}
    (hu : ∀ᶠ i in atTop, u i ∈ interval) (ht : t ∈ interval) (hl : Tendsto u atTop (𝓝 t))
    {E : Set ℝ} (he : IsOpen E) :
    Q {ω | B ω t ∈ E} ≤ liminf (fun i => P i {S | X i S (u i) ∈ E}) atTop := by
  have h' : PathLimit interval atTop P (fun i S _ => X i S (u i)) Q (fun ω _ => B ω t) := by
    apply h.transfer_all
    filter_upwards [hc] with ω hω
    intro ε hε
    have hh : Tendsto (fun i => B ω (u i)) atTop (𝓝 (B ω t)) :=
      (hω t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,hu⟩)
    refine ⟨ε/2,half_pos hε,?_⟩
    filter_upwards [hu,Metric.tendsto_nhds.mp hh (ε/2) (half_pos hε)] with i hi hh'
    rw [Real.dist_eq] at hh'
    intro S hS _ _
    exact (abs_sub_le _ (B ω (u i)) _).trans_lt
      ((add_lt_add (hS _ hi) hh').trans_eq (add_halves _))
  exact h' _ (eval_open (t := 0) (by simp [interval]) he)

lemma eval_vector_limit (h : PathLimit interval atTop P X Q B)
    {u : Vector d} (hu : ∀ i, u i ∈ interval) {E : Set (Vector d)} (he : IsOpen E) :
    Q {ω | (fun j => B ω (u j)) ∈ E} ≤
      liminf (fun i => P i {S | (fun j => X i S (u j)) ∈ E}) atTop :=
  h _ (eval_vector_open hu he)

lemma increments_limit (h : PathLimit interval atTop P X Q B)
    {s t : Vector d} (hs : Inside s t) {E : Set (Vector d)} (he : IsOpen E) :
    Q {ω | diffVec s t (B ω) ∈ E} ≤
      liminf (fun i => P i {S | diffVec s t (X i S) ∈ E}) atTop :=
  h _ (increments_open hs he)

variable {μ v : ℝ} {N M : ℕ → ℕ} [IsProbabilityMeasure Q]

theorem finite_dimensional (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    (hn : Tendsto N atTop atTop) (hm : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i)
    {u : Vector d} (hu : ∀ i, u i ∈ interval) {E : Set (Vector d)} (he : IsOpen E) :
    Q {ω | (fun j => B ω (u j)) ∈ E} ≤
      liminf (fun i => (law (M i) (N i)).toMeasure
        {S | (fun j => unitPath μ v (M i) (N i) S (u j)) ∈ E}) atTop :=
  eval_vector_limit (grid_limit h hB N M hn hm hd) hu he

theorem prefix_increments (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    (hn : Tendsto N atTop atTop) (hm : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i)
    {s t : Vector d} (hs : Inside s t) {E : Set (Vector d)} (he : IsOpen E) :
    Q {ω | diffVec s t (B ω) ∈ E} ≤
      liminf (fun i => (law (M i) (N i)).toMeasure
        {S | diffVec s t (unitPath μ v (M i) (N i) S) ∈ E}) atTop :=
  increments_limit (grid_limit h hB N M hn hm hd) hs he

theorem moving_gaussian (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    (hn : Tendsto N atTop atTop) (hm : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i)
    {u : ℕ → ℝ} {t : ℝ} (hu : ∀ᶠ i in atTop, u i ∈ interval)
    (ht : t ∈ interval) (hl : Tendsto u atTop (𝓝 t))
    {E : Set ℝ} (he : IsOpen E) :
    normal t E ≤ liminf (fun i => (law (M i) (N i)).toMeasure
      {S | unitPath μ v (M i) (N i) S (u i) ∈ E}) atTop := by
  rw [normal,← hB.marginal ht,Measure.map_apply (hB.coord _ ht) he.measurableSet]
  exact moving_limit (grid_limit h hB N M hn hm hd) hB.paths hu ht hl he

theorem terminal_gaussian (h : Absolute μ v) (hB : StandardBrownian Q B 1)
    (hn : Tendsto N atTop atTop) (hm : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i)
    {E : Set ℝ} (he : IsOpen E) :
    gaussianReal 0 1 E ≤ liminf (fun i => (law (M i) (N i)).toMeasure
      {S | scaled μ v (N i) (N i) (F S) ∈ E}) atTop := by
  have ht : (1:ℝ) ∈ interval := by simp [interval]
  have hh := moving_gaussian h hB hn hm hd (u := fun _ => 1) (Eventually.of_forall fun _ => ht)
    ht tendsto_const_nhds he
  rw [normal,Real.toNNReal_one] at hh
  refine hh.trans (liminf_le_liminf ?_)
  filter_upwards with i
  apply measure_mono_ae
  filter_upwards [(law (M i) (N i)).ae_atoms] with S hS
  intro hx
  change unitPath μ v (M i) (N i) S 1 ∈ E at hx
  rw [unitPath_eq,mesh_one,prefixValue,pre,inter_eq_left.mpr ((bits_atoms _).mp hS)] at hx
  exact hx


end
end FirstBatch.IV.Grid
