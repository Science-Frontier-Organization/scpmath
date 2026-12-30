import FirstBatch.IV.CLTPoissonSpace
import FirstBatch.IV.CLTPoissonMeasurable
import FirstBatch.IV.CLTEvaluation

/-! # IV §4. True weak convergence on C[0,1] and at moving observations -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Cloud}
    {Q : Measure Γ} [IsProbabilityMeasure Q] {B : Γ → Trajectory}
    {μ v t : ℝ}

theorem Process.weak_interpolation (p : Process P A volume)
    (h : Absolute μ v) (hB : StandardBrownian Q B 1) :
    Tendsto (fun T : ℝ => pathLaw P (pack_aemeasurable
      (ae_of_all P fun ω => (continuous_lineY A μ v T ω).continuousOn)
      (fun s _ => p.lineY_coord μ v T s))) atTop
      (𝓝 (pathLaw Q (brownian_pack hB))) :=
  weak_path (p.interpolation_limit h hB)
    (fun T => ae_of_all P fun ω => (continuous_lineY A μ v T ω).continuousOn)
    (fun T s _ => p.lineY_coord μ v T s) hB.paths fun s hs => (hB.coord s hs).aemeasurable

/-- Varying observation times. Deterministic convergence of u(T) suffices. -/
theorem Process.moving_open (p : Process P A volume) (h : Absolute μ v)
    (hB : StandardBrownian Q B 1) {u : ℝ → ℝ} (hu : ∀ᶠ T in atTop, u T ∈ Grid.interval)
    (ht : t ∈ Grid.interval) (hl : Tendsto u atTop (𝓝 t)) {E : Set ℝ} (he : IsOpen E) :
    normal t E ≤ liminf (fun T => P {ω | Y A μ v T ω (u T) ∈ E}) atTop := by
  have h' : PathLimit Grid.interval atTop (fun _ : ℝ => P)
      (fun T ω _ => Y A μ v T ω (u T)) Q (fun ω _ => B ω t) := by
    apply (p.path_limit h hB).transfer_all
    filter_upwards [hB.paths] with ω hω
    intro ε hε
    have hh : Tendsto (fun T => B ω (u T)) atTop (𝓝 (B ω t)) :=
      (hω t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,hu⟩)
    refine ⟨ε/2,half_pos hε,?_⟩
    filter_upwards [hu,Metric.tendsto_nhds.mp hh (ε/2) (half_pos hε)] with T hT hh'
    rw [Real.dist_eq] at hh'
    intro z hz _ _
    exact (abs_sub_le _ (B ω (u T)) _).trans_lt
      ((add_lt_add (hz _ hT) hh').trans_eq (add_halves _))
  rw [normal,← hB.marginal ht,Measure.map_apply (hB.coord _ ht) he.measurableSet]
  exact h'.eval_open (t := 0) (by simp [Grid.interval]) he

/-- Equation (4.30), as weak convergence of actual probability measures. -/
theorem Process.moving_weak (p : Process P A volume) (h : Absolute μ v)
    (hB : StandardBrownian Q B 1) {u : ℝ → ℝ} (hu : ∀ᶠ T in atTop, u T ∈ Grid.interval)
    (ht : t ∈ Grid.interval) (hl : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun T => probabilityLaw (P.map (fun ω => Y A μ v T ω (u T)))
      (isProbabilityMeasure_map (p.Y_coord μ v T (u T)))) atTop
      (𝓝 (probabilityLaw (normal t) inferInstance)) := by
  haveI : ∀ T, IsProbabilityMeasure (P.map (fun ω => Y A μ v T ω (u T))) :=
    fun T => isProbabilityMeasure_map (p.Y_coord μ v T (u T))
  apply weak_of_open (P := fun T => P.map (fun ω => Y A μ v T ω (u T))) (Q := normal t)
  intro E he
  simp_rw [fun T => Measure.map_apply_of_aemeasurable (p.Y_coord μ v T (u T)) he.measurableSet]
  exact p.moving_open h hB hu ht hl he

theorem Process.scalar_weak (p : Process P A volume) (h : Absolute μ v)
    (hB : StandardBrownian Q B 1) :
    Tendsto (fun T => probabilityLaw (P.map (fun ω => (F A ω T - μ*T) / Real.sqrt (v*T)))
      (isProbabilityMeasure_map (((p.F_coord T).sub_const (μ*T)).div_const _))) atTop
      (𝓝 (probabilityLaw (gaussianReal 0 1) inferInstance)) := by
  have he : (1:ℝ) ∈ Grid.interval := by simp [Grid.interval]
  simpa only [normal,Real.toNNReal_one,Y,mul_one] using
    p.moving_weak h hB (u := fun _ => 1) (Eventually.of_forall fun _ => he) he tendsto_const_nhds

omit [IsProbabilityMeasure P] in
lemma Process.diffVec_coord (p : Process P A volume) (μ v T : ℝ) {d : ℕ}
    (s u : Grid.Vector d) :
    AEMeasurable (fun ω => diffVec s u (Y A μ v T ω)) P :=
  aemeasurable_pi_lambda _ fun i => (p.Y_coord μ v T (u i)).sub (p.Y_coord μ v T (s i))

/-- Equation (4.17), including all the cut defects in the actual prefixes. -/
theorem Process.increments_weak (p : Process P A volume) (h : Absolute μ v)
    (hB : StandardBrownian Q B 1) {d : ℕ} {s u : Grid.Vector d} (hs : Inside s u) :
    Tendsto (fun T => probabilityLaw (P.map (fun ω => diffVec s u (Y A μ v T ω)))
      (isProbabilityMeasure_map (p.diffVec_coord μ v T s u))) atTop
      (𝓝 (probabilityLaw (Q.map (fun ω => diffVec s u (B ω))) (isProbabilityMeasure_map
        (measurable_pi_lambda _ (diff_measurable hB hs)).aemeasurable))) := by
  have hy : Measurable (fun ω => diffVec s u (B ω)) :=
    measurable_pi_lambda _ (diff_measurable hB hs)
  haveI : ∀ T, IsProbabilityMeasure (P.map (fun ω => diffVec s u (Y A μ v T ω))) :=
    fun T => isProbabilityMeasure_map (p.diffVec_coord μ v T s u)
  haveI : IsProbabilityMeasure (Q.map (fun ω => diffVec s u (B ω))) :=
    isProbabilityMeasure_map hy.aemeasurable
  apply weak_of_open (P := fun T => P.map (fun ω => diffVec s u (Y A μ v T ω)))
    (Q := Q.map (fun ω => diffVec s u (B ω)))
  intro E he
  rw [Measure.map_apply hy he.measurableSet]
  simp_rw [fun T => Measure.map_apply_of_aemeasurable (p.diffVec_coord μ v T s u) he.measurableSet]
  exact p.path_limit h hB _ (increments_open hs he)


end
end FirstBatch.IV.Poisson
