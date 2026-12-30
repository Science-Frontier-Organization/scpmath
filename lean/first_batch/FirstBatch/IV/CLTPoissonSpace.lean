import FirstBatch.IV.CLTPoissonClock
import FirstBatch.IV.WeakLaw
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # IV §4.3. Measurable random elements of C[0,1] -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


abbrev PathSpace := C(↥(Set.Icc (0:ℝ) 1), ℝ)

scoped instance pathMeasurable : MeasurableSpace PathSpace := borel _
scoped instance pathBorel : BorelSpace PathSpace := ⟨rfl⟩

/-- The value on exceptional discontinuous samples is immaterial. -/
def pack (f : Trajectory) : PathSpace :=
  if h : ContinuousOn f Grid.interval then ⟨_,h.restrict⟩ else 0

lemma pack_apply {f : Trajectory} (h : ContinuousOn f Grid.interval) (t : ↥Grid.interval) :
    pack f t = f t := by rw [pack,dif_pos h]; rfl

def polygon (n : ℕ) (x : Grid.Vector (n+1)) : PathSpace where
  toFun t := x 0 + ∑ i : Fin n, ramp n i.val t * (x i.succ - x i.castSucc)
  continuous_toFun := by unfold ramp; fun_prop

lemma polygon_continuous (n : ℕ) : Continuous (polygon n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Grid.Vector (n+1) × ↥Grid.interval =>
    z.1 0 + ∑ i : Fin n, ramp n i.val z.2 * (z.1 i.succ - z.1 i.castSucc))
  unfold ramp
  fun_prop

lemma polygon_eq (n : ℕ) (f : Trajectory) (t : ↥Grid.interval) :
    polygon n (fun i => f (knot n i.val)) t = interpolate n f t := by
  simp [polygon,interpolate,leftTime,rightTime,knot]

lemma polygon_tendsto {f : Trajectory} (hf : ContinuousOn f Grid.interval) :
    Tendsto (fun n => polygon n (fun i => f (knot n i.val))) atTop (𝓝 (pack f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [interpolate_close hf hε] with n hn
  rw [ContinuousMap.dist_lt_iff hε]
  intro t
  rw [polygon_eq,pack_apply hf,Real.dist_eq]
  exact hn f (fun _ _ => by simpa using half_pos hε) _ t.property

lemma knot_mem (n : ℕ) (i : Fin (n+1)) : knot n i.val ∈ Grid.interval := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [Grid.interval,knot]
  unfold knot
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {X : Ω → Trajectory} {B : Γ → Trajectory}

theorem pack_aemeasurable (hc : ∀ᵐ ω ∂P, ContinuousOn (X ω) Grid.interval)
    (hm : ∀ t ∈ Grid.interval, AEMeasurable (fun ω => X ω t) P) :
    AEMeasurable (fun ω => pack (X ω)) P := by
  let f := fun n ω => polygon n (fun i => X ω (knot n i.val))
  apply aemeasurable_of_tendsto_metrizable_ae (f := f) atTop
  · intro n
    exact (polygon_continuous n).measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ fun i => hm _ (knot_mem n i))
  · exact hc.mono fun _ hω => polygon_tendsto hω

lemma brownian_pack (hB : StandardBrownian Q B 1) :
    AEMeasurable (fun ω => pack (B ω)) Q :=
  pack_aemeasurable hB.paths fun t ht => (hB.coord t ht).aemeasurable

def pathEnvelope (U : Set PathSpace) : Set Trajectory :=
  {f | ∃ δ > 0, ∀ g : PathSpace, (∀ t : ↥Grid.interval, |g t - f t| < δ) → g ∈ U}

lemma envelope_open (U : Set PathSpace) : UniformOpen Grid.interval (pathEnvelope U) := by
  intro f hf
  obtain ⟨δ,hδ,h⟩ := hf
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro g hg
  refine ⟨δ/2,half_pos hδ,fun y hy => h y ?_⟩
  intro t
  exact (abs_sub_le _ (g t) _).trans_lt
    ((add_lt_add (hy t) (hg _ t.property)).trans_eq (add_halves _))

lemma envelope_iff {U : Set PathSpace} (ho : IsOpen U) {f : Trajectory}
    (hc : ContinuousOn f Grid.interval) : f ∈ pathEnvelope U ↔ pack f ∈ U := by
  constructor
  · rintro ⟨δ,hδ,p⟩
    exact p _ fun t => by simpa only [pack_apply hc,sub_self,abs_zero] using hδ
  · intro h
    obtain ⟨δ,hδ,p⟩ := Metric.isOpen_iff.mp ho _ h
    refine ⟨δ,hδ,fun y hy => p (Metric.mem_ball.mpr ((ContinuousMap.dist_lt_iff hδ).mpr ?_))⟩
    intro t
    rw [Real.dist_eq,pack_apply hc]
    exact hy t

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def pathLaw {X : Ω → Trajectory} (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : AEMeasurable (fun ω => pack (X ω)) P) :=
  probabilityLaw (P.map (fun ω => pack (X ω))) (isProbabilityMeasure_map hm)

/-- Actual weak convergence in the mathlib topology of Borel probability
measures on the normed space of continuous paths. -/
theorem weak_path {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Z : ι → Ω → Trajectory}
    (h : PathLimit Grid.interval l (fun _ : ι => P) Z Q B)
    (hc : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (Z i ω) Grid.interval)
    (hz : ∀ i t, t ∈ Grid.interval → AEMeasurable (fun ω => Z i ω t) P)
    (bc : ∀ᵐ ω ∂Q, ContinuousOn (B ω) Grid.interval)
    (bm : ∀ t, t ∈ Grid.interval → AEMeasurable (fun ω => B ω t) Q) :
    Tendsto (fun i => pathLaw P (pack_aemeasurable (hc i) (hz i))) l
      (𝓝 (pathLaw Q (pack_aemeasurable bc bm))) := by
  have hm := fun i => pack_aemeasurable (hc i) (hz i)
  have hB := pack_aemeasurable bc bm
  letI : ∀ i, IsProbabilityMeasure (P.map (fun ω => pack (Z i ω))) :=
    fun i => isProbabilityMeasure_map (hm i)
  letI : IsProbabilityMeasure (Q.map (fun ω => pack (B ω))) :=
    isProbabilityMeasure_map hB
  apply weak_of_open (P := fun i => P.map (fun ω => pack (Z i ω)))
    (Q := Q.map (fun ω => pack (B ω)))
  intro U ho
  rw [Measure.map_apply_of_aemeasurable hB ho.measurableSet]
  refine le_trans (measure_mono_ae ?_) ((h _ (envelope_open U)).trans (liminf_le_liminf ?_))
  · filter_upwards [bc] with ω hω hmem
    exact (envelope_iff ho hω).mpr hmem
  · filter_upwards with i
    rw [Measure.map_apply_of_aemeasurable (hm i) ho.measurableSet]
    apply measure_mono_ae
    filter_upwards [hc i] with ω hω hmem
    exact (envelope_iff ho hω).mp hmem


end
end FirstBatch.IV.Poisson
