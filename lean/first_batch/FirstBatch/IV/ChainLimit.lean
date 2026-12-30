import FirstBatch.IV.ChainLaw
import FirstBatch.IV.BorelLimit

/-! # The functional limit on uniform ordered chains of each finite size -/

open FirstBatch.IV.Checks MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV.Chain

noncomputable section

variable {b n : ℕ} {μ σ v : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {B : Ω → Trajectory}

def observedVertex (n : ℕ) (t : ℝ) : Fin (n+1) :=
  ⟨min ⌊(n:ℝ) * t⌋₊ n,Nat.lt_succ_of_le (min_le_right ..)⟩

lemma vertex_eq {t : ℝ} (ht : t ∈ Grid.interval) :
    (observedVertex n t).val = ⌊(n:ℝ)*t⌋₊ := by
  have he := Nat.floor_mono (mul_le_of_le_one_right (Nat.cast_nonneg n : (0:ℝ) ≤ n) ht.2)
  rw [Nat.floor_natCast] at he
  exact min_eq_left he

def logTreePath (μ σ : ℝ) (g : Graph b n) (t : ℝ) :=
  (Real.log (leaves (subtree g (observedVertex n t))) - μ * Real.sqrt (n*t)) /
    (σ * fourthRoot n)

lemma path_eq (μ σ : ℝ) (g : Graph b n) :
    Set.EqOn (mainPath (extend (forget g)) μ σ n) (logTreePath μ σ g) Grid.interval := by
  intro t ht
  rw [logTreePath,subtree,(expand_counts _ _).1,vertex_eq ht]
  rfl

theorem log_tree_cadlag (μ σ : ℝ) (g : Graph b n) :
    CadlagOnUnit (logTreePath μ σ g) :=
  Poisson.cadlag_change (mainPath_cadlag ..) (path_eq μ σ g)

lemma sample_log_tree (n : ℕ) (μ σ : ℝ) (ω : Sample b) :
    Poisson.toD (logTreePath μ σ (sampleGraph n ω)) = Poisson.toD (mainPath (history ω) μ σ n) := by
  apply Poisson.DPath.ext
  funext t
  by_cases ht : t ∈ Grid.interval
  · rw [← Poisson.toD_eq (log_tree_cadlag ..) ht,← Poisson.toD_eq (mainPath_cadlag ..) ht,
      logTreePath,sample_subtree,vertex_eq ht]
    rfl
  · rw [Poisson.DPath.outside _ _ ht,Poisson.DPath.outside _ _ ht]

def treeLaw (b n : ℕ) (μ σ : ℝ) :=
  Poisson.dLaw (X := logTreePath μ σ) (graphLaw b n) (measurable_of_countable _).aemeasurable

theorem tree_law_eq (b n : ℕ) (μ σ : ℝ) :
    treeLaw b n μ σ = logPathLaw b n μ σ := by
  apply Subtype.ext
  change (graphLaw b n).map (fun g => Poisson.toD (logTreePath μ σ g)) =
    (pointerLaw b).map (fun ω => Poisson.toD (mainPath (history ω) μ σ n))
  rw [← (uniform b n).map_eq,Measure.map_map (measurable_of_countable _) (sample_measurable b n)]
  exact congrArg (Measure.map · (pointerLaw b)) (funext (sample_log_tree n μ σ))

/-- Each prelimit law is taken directly over the finite uniform distribution
on ordered graphs and uses only the numbers of leaves of their subtrees. -/
theorem weak_tree_limit (hb : 0 < b) (h : Grid.Absolute μ v)
    (hB : StandardBrownian Q B 1) :
    Tendsto (fun n => treeLaw b n (drift b μ) (volatility b v))
      atTop (𝓝 (sqrtPathLaw hB)) := by
  simp_rw [tree_law_eq]
  exact (h.forward hb hB).weak_J1

end
end FirstBatch.IV.Chain
