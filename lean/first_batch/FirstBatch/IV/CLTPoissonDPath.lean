import FirstBatch.IV.CLTPoissonMetric
import FirstBatch.IV.CLTPoissonRegulated

/-! # The Borel space D[0,1] with the bounded J₁ metric -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


lemma cadlag_change {f g : Trajectory} (hf : CadlagOnUnit f)
    (hg : Set.EqOn f g Grid.interval) : CadlagOnUnit g := by
  constructor
  · intro t ht
    apply (hf.1 t ht).congr_of_eventuallyEq _ (hg (show t ∈ Grid.interval from ⟨ht.1,ht.2.le⟩)).symm
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
      with x hx hy
    exact (hg (show x ∈ Grid.interval from ⟨ht.1.trans hx,le_of_lt hy⟩)).symm
  · intro t ht
    obtain ⟨z,hz⟩ := hf.2 t ht
    refine ⟨z,hz.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)]
      with x hx hy
    exact hg (show x ∈ Grid.interval from ⟨le_of_lt hy,(le_of_lt hx).trans ht.2⟩)

/-- Paths are represented uniquely by zero extension outside the unit interval. -/
@[ext] structure DPath where
  val : Trajectory
  regular : CadlagOnUnit val
  outside : ∀ t, t ∉ Grid.interval → val t = 0

instance dMetric : MetricSpace DPath where
  dist f g := jDist f.val g.val
  dist_self f := jDist_self _
  dist_comm f g := jDist_symm _ _
  dist_triangle f g h := jDist_triangle _ _ _
  eq_of_dist_eq_zero := by
    intro f g h
    apply DPath.ext
    funext t
    by_cases ht : t ∈ Grid.interval
    · exact jDist_zero f.regular g.regular h ht
    · exact (f.outside t ht).trans (g.outside t ht).symm

instance dMeasurable : MeasurableSpace DPath := borel _
instance dBorel : BorelSpace DPath := ⟨rfl⟩

def toD (f : Trajectory) : DPath :=
  if h : CadlagOnUnit f then
    ⟨Grid.interval.indicator f,
      cadlag_change h (fun _ ht => (Set.indicator_of_mem ht f).symm),
      fun _ ht => by simp [ht]⟩
  else
    ⟨fun _ => 0,cadlag_of_continuousOn continuousOn_const,fun _ _ => rfl⟩

lemma toD_eq {f : Trajectory} (h : CadlagOnUnit f) : Set.EqOn f (toD f).val Grid.interval := by
  intro t ht
  simp [toD,h,ht]

lemma dist_toD_le {f g : Trajectory} (hf : CadlagOnUnit f) (hg : CadlagOnUnit g) {r : ℝ}
    (hr : 0 < r) (h : J1Near f g r) : dist (toD f) (toD g) ≤ r :=
  jDist_le hr (j1_change h (toD_eq hf) (toD_eq hg))

lemma sampleStep_cadlag (n : ℕ) (z : Grid.Vector (n+1)) :
    CadlagOnUnit (sampleStep n z) := by
  have hc : Continuous (fun t : ℝ => n*t) := by fun_prop
  let w := fun k => z ⟨min k n,Nat.lt_succ_of_le (min_le_right _ _)⟩
  constructor
  · intro t ht
    have he : (fun _ => sampleStep n z t) =ᶠ[𝓝[≥] t] sampleStep n z := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        ((hc.tendsto t).eventually (gt_mem_nhds (Nat.lt_floor_add_one ((n:ℝ)*t))))]
        with x hx hu
      have h := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (show t ≤ x from hx) (Nat.cast_nonneg n : (0:ℝ) ≤ n))
      have h' : ⌊(n:ℝ)*x⌋₊ < ⌊(n:ℝ)*t⌋₊ + 1 :=
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) (ht.1.trans hx))).mpr (by simpa using hu)
      exact congrArg w (le_antisymm h (Nat.le_of_lt_succ h'))
    exact tendsto_const_nhds.congr' he
  · intro t ht
    rcases eq_or_ne n 0 with rfl|hn
    · exact ⟨z 0,tendsto_const_nhds.congr' (Eventually.of_forall fun x =>
        congrArg z (Fin.ext (by simp)))⟩
    let k := ⌈(n:ℝ)*t⌉₊ - 1
    have ht' : 0 < (n:ℝ)*t := mul_pos (by positivity) ht.1
    have hceil := Nat.ceil_pos.mpr ht'
    have hl : (k:ℝ) < (n:ℝ)*t := by
      rw [show k = ⌈(n:ℝ)*t⌉₊ - 1 from rfl,Nat.cast_sub hceil,Nat.cast_one]
      linarith [Nat.ceil_lt_add_one ht'.le]
    refine ⟨w k,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((hc.tendsto t).eventually (lt_mem_nhds hl))] with x hx hx'
    have h₁ : (k:ℝ) < (n:ℝ)*x := hx'
    have h₂ : (n:ℝ)*x < ((k+1:ℕ):ℝ) := by
      rw [show k+1 = ⌈(n:ℝ)*t⌉₊ by unfold k; omega]
      exact (mul_lt_mul_of_pos_left (show x < t from hx) (by positivity)).trans_le (Nat.le_ceil _)
    have hp : 0 ≤ (n:ℝ)*x := (Nat.cast_nonneg k).trans h₁.le
    exact congrArg w (le_antisymm ((Nat.le_floor_iff hp).mpr h₁.le)
      (Nat.le_of_lt_succ ((Nat.floor_lt hp).mpr h₂)))

def stairD (n : ℕ) (z : Grid.Vector (n+1)) := toD (sampleStep n z)

lemma stairD_continuous (n : ℕ) : Continuous (stairD n) := by
  apply Metric.continuous_iff.mpr
  intro y ε hε
  refine ⟨ε/2,half_pos hε,?_⟩
  intro z hz
  refine lt_of_le_of_lt (dist_toD_le (sampleStep_cadlag n z) (sampleStep_cadlag n y)
    (half_pos hε) (j1_of_near (half_pos hε) ?_)) (half_lt_self hε)
  intro t _
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist z y _).trans_lt hz

theorem stairD_tendsto {f : Trajectory} (h : CadlagOnUnit f) :
    Tendsto (fun n => stairD n (fun i => f (knot n i.val))) atTop (𝓝 (toD f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [samplePath_near h (half_pos hε)] with n hn
  exact (dist_toD_le (sampleStep_cadlag n _) h (half_pos hε) hn).trans_lt (half_lt_self hε)


end
end FirstBatch.IV.Poisson
