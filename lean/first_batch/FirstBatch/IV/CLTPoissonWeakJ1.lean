import FirstBatch.IV.CLTPoissonDPath

/-! # J₁ convergence as weak convergence of Borel probability laws on D[0,1]

A.e. càdlàg paths together with measurable coordinates suffice. No
separate path-space measurability assumption is required.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


def dEnvelope (U : Set DPath) : Set Trajectory :=
  {f | ∃ δ > 0, ∀ g : DPath, J1Near g.val f δ → g ∈ U}

lemma dEnvelope_open (U : Set DPath) : J1Open (dEnvelope U) := by
  rintro f ⟨δ,hδ,h⟩
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro g e he₀ he₁ he hg
  have h₁ : J1Near g f (δ/2) := ⟨e,he₀,he₁,he,hg⟩
  refine ⟨δ/2,half_pos hδ,fun x hx => h x ?_⟩
  simpa only [add_halves] using hx.trans h₁

lemma dEnvelope_iff {f : Trajectory} (hf : CadlagOnUnit f) {U : Set DPath}
    (hU : IsOpen U) : f ∈ dEnvelope U ↔ toD f ∈ U := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    refine h _ (j1_of_near hδ ?_)
    intro t ht
    simpa only [← toD_eq hf ht,sub_self,abs_zero] using hδ
  · intro h
    obtain ⟨δ,hδ,h₁⟩ := Metric.isOpen_iff.mp hU _ h
    refine ⟨δ/2,half_pos hδ,?_⟩
    intro g hg
    exact h₁ (Metric.mem_ball.mpr ((jDist_le (half_pos hδ)
      (j1_change hg (show Set.EqOn g.val g.val Grid.interval from fun _ _ => rfl) (toD_eq hf))).trans_lt (half_lt_self hδ)))

lemma toD_near_iff {f g : Trajectory} (hf : CadlagOnUnit f) (hg : CadlagOnUnit g)
    {r : ℝ} (hr : r ≤ 1) :
    dist (toD f) (toD g) < r ↔ ∃ δ, 0 < δ ∧ δ < r ∧ J1Near f g δ := by
  constructor
  · intro h
    obtain ⟨δ,hd,hd'⟩ := exists_between h
    exact ⟨δ,dist_nonneg.trans_lt hd,hd',j1_change (j1_of_dist (hd'.le.trans hr) hd)
      (toD_eq hf).symm (toD_eq hg).symm⟩
  · rintro ⟨δ,hδ,hd,h⟩
    exact (dist_toD_le hf hg hδ h).trans_lt hd

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {X : Ω → Trajectory} {Y : Γ → Trajectory}

theorem toD_aemeasurable (hc : ∀ᵐ ω ∂P, CadlagOnUnit (X ω))
    (hm : ∀ t ∈ Grid.interval, AEMeasurable (fun ω => X ω t) P) :
    AEMeasurable (fun ω => toD (X ω)) P := by
  let f := fun n ω => stairD n (fun i => X ω (knot n i.val))
  apply aemeasurable_of_tendsto_metrizable_ae (f := f) atTop
  · intro n
    exact (stairD_continuous n).measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ fun i => hm _ (knot_mem n i))
  · exact hc.mono fun _ hω => stairD_tendsto hω

theorem J1_event (hc : ∀ᵐ ω ∂P, CadlagOnUnit (X ω))
    (hm : ∀ t ∈ Grid.interval, AEMeasurable (fun ω => X ω t) P) {E : Set Trajectory}
    (hE : J1Open E) : NullMeasurableSet (X ⁻¹' E) P := by
  have ho : IsOpen {g : DPath | g.val ∈ E} := by
    apply Metric.isOpen_iff.mpr
    intro g hg
    obtain ⟨δ,hδ,hu⟩ := hE g.val hg
    refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
    intro f hf
    have he : jDist f.val g.val < min δ 1 := Metric.mem_ball.mp hf
    obtain ⟨e,h₀,h₁,ht,hv⟩ := j1_increase (j1_of_dist (min_le_right _ _) he) (min_le_left _ _)
    exact hu f.val e h₀ h₁ ht hv
  have h := (toD_aemeasurable hc hm).nullMeasurableSet_preimage ho.measurableSet
  refine h.congr ?_
  filter_upwards [hc] with ω hω
  apply propext
  constructor
  · intro h
    obtain ⟨δ,hδ,hu⟩ := hE.uniform (toD (X ω)).val h
    exact hu _ fun t ht => by rw [toD_eq hω ht,sub_self,abs_zero]; exact hδ
  · intro h
    obtain ⟨δ,hδ,hu⟩ := hE.uniform (X ω) h
    exact hu _ fun t ht => by rw [toD_eq hω ht,sub_self,abs_zero]; exact hδ

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def dLaw {X : Ω → Trajectory} (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : AEMeasurable (fun ω => toD (X ω)) P) : ProbabilityMeasure DPath :=
  probabilityLaw (P.map (fun ω => toD (X ω))) (isProbabilityMeasure_map hm)

theorem weak_J1 {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Z : ι → Ω → Trajectory}
    (h : J1Limit l P Z Q Y)
    (hc : ∀ i, ∀ᵐ ω ∂P, CadlagOnUnit (Z i ω))
    (hm : ∀ i t, t ∈ Grid.interval → AEMeasurable (fun ω => Z i ω t) P)
    (bm : ∀ t, t ∈ Grid.interval → AEMeasurable (fun ω => Y ω t) Q) :
    Tendsto (fun i => dLaw P (toD_aemeasurable (hc i) (hm i))) l
      (𝓝 (dLaw Q (toD_aemeasurable h.2.1 bm))) := by
  have hz := fun i => toD_aemeasurable (hc i) (hm i)
  have hy := toD_aemeasurable h.2.1 bm
  letI : ∀ i, IsProbabilityMeasure (P.map (fun ω => toD (Z i ω))) :=
    fun i => isProbabilityMeasure_map (hz i)
  letI : IsProbabilityMeasure (Q.map (fun ω => toD (Y ω))) :=
    isProbabilityMeasure_map hy
  apply weak_of_open (P := fun i => P.map (fun ω => toD (Z i ω)))
    (Q := Q.map (fun ω => toD (Y ω)))
  intro U ho
  rw [Measure.map_apply_of_aemeasurable hy ho.measurableSet]
  refine le_trans (measure_mono_ae ?_) ((h.2.2 _ (dEnvelope_open U)).trans
    (liminf_le_liminf ?_))
  · filter_upwards [h.2.1] with ω hω hmem
    exact (dEnvelope_iff hω ho).mpr hmem
  · filter_upwards with i
    rw [Measure.map_apply_of_aemeasurable (hz i) ho.measurableSet]
    apply measure_mono_ae
    filter_upwards [hc i] with ω hω hmem
    exact (dEnvelope_iff hω ho).mp hmem


end
end FirstBatch.IV.Poisson
