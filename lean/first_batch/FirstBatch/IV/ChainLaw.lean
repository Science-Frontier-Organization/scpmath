import FirstBatch.IV.ChainTree
import FirstBatch.IV.HistoryMean

/-! # Uniform finite chains as the actual marginals of the pointer process -/

open FirstBatch.IV.Checks Finset MeasureTheory
open scoped Classical ENNReal

namespace FirstBatch.IV.Chain

noncomputable section

variable {b n : ℕ}

def sampleGraph (n : ℕ) (ω : Sample b) : Graph b n := encode (readBook n ω)

def graphLaw (b n : ℕ) : Measure (Graph b n) :=
  (PMF.uniformOfFintype (Graph b n)).toMeasure

instance law_probability (b n : ℕ) : IsProbabilityMeasure (graphLaw b n) := by
  unfold graphLaw
  infer_instance

lemma graph_atom (g : Graph b n) : graphLaw b n {g} = ((n.factorial : ℝ≥0∞)^b)⁻¹ := by
  rw [graphLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,graph_count,Nat.cast_pow]

lemma sample_measurable (b n : ℕ) : Measurable (sampleGraph (b := b) n) := by
  intro D _
  apply finite_observable (slots b n)
  intro x hx y h
  have he : readBook n x = readBook n y := by
    funext i j
    exact h (i.val,j) ((mem_slots _ _ _).mpr i.isLt)
  exact show sampleGraph n y ∈ D by rw [sampleGraph,← he]; exact hx

lemma sum_graphs (n : ℕ) (f : Graph b n → ℝ) :
    (∑ g, f g) =
      (n.factorial:ℝ)^b * ∫ ω, f (sampleGraph n ω) ∂pointerLaw b := by
  rw [← Equiv.sum_comp (bookEquiv b n) f]
  exact sum_books n fun u => f (encode u)

theorem sample_atom (g : Graph b n) :
    (pointerLaw b).real (sampleGraph n ⁻¹' {g}) = ((n.factorial : ℝ)^b)⁻¹ := by
  have hm := sample_measurable b n (measurableSet_singleton g)
  let f := ({g} : Set (Graph b n)).indicator (fun _ => (1:ℝ))
  have he : (fun ω => f (sampleGraph n ω)) =
      (sampleGraph n ⁻¹' {g}).indicator (fun _ => (1:ℝ)) := by
    ext
    simp [f,Set.indicator]
  have hs := sum_graphs n f
  have hu : (∑ g, f g) = 1 := by simp [f,Set.indicator]
  rw [hu,he,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at hs
  have ht : 0 < (n.factorial:ℝ)^b := pow_pos (by exact_mod_cast Nat.factorial_pos n) b
  apply mul_left_cancel₀ ht.ne'
  rw [← hs,mul_inv_cancel₀ ht.ne']

theorem uniform (b n : ℕ) :
    MeasurePreserving (sampleGraph n) (pointerLaw b) (graphLaw b n) := by
  refine ⟨sample_measurable b n,Measure.ext_of_singleton fun g => ?_⟩
  rw [Measure.map_apply (sample_measurable b n) (measurableSet_singleton _)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,sample_atom,graph_atom]
  simp

theorem sample_subtree (ω : Sample b) (u : Fin (n+1)) :
    leaves (subtree (sampleGraph n ω) u) = adder (history ω) u.val := by
  rw [subtree,(expand_counts _ _).1,sampleGraph,forget_encode]
  exact sample_agree ω (Nat.le_of_lt_succ u.isLt)

theorem sample_counts (hb : 0 < b) (n : ℕ) (ω : Sample b) :
    leaves (decompress (sampleGraph n ω)) = adder (history ω) n ∧
    branches (decompress (sampleGraph n ω)) = internal (history ω) n := by
  have he := sample_subtree ω (Fin.last n)
  refine ⟨he,?_⟩
  rw [decompress_branches hb,internal_eq _ hb]
  exact congrArg (fun k => (k-1)/b) he

/-- Exact joint distribution, including the dependence of the two counts. -/
theorem joint_counts (hb : 0 < b) (n : ℕ) :
    (graphLaw b n).map (fun g => (leaves (decompress g),branches (decompress g))) =
      (pointerLaw b).map (fun ω => (adder (history ω) n,internal (history ω) n)) := by
  rw [← (uniform b n).map_eq,Measure.map_map (measurable_of_countable _) (sample_measurable b n)]
  congr 1
  funext ω
  exact Prod.ext (sample_counts hb n ω).1 (sample_counts hb n ω).2

end
end FirstBatch.IV.Chain
