import FirstBatch.IV.CLTRosenthalSum

/-! # IV Appendix A.2. Rosenthal's inequality for independent centered real variables

The argument uses a maximum over the finitely many subset sums at order
k−2. It needs no symmetry, boundedness, or higher moments. -/

namespace FirstBatch.IV.Rosenthal
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {H : ι → Ω → ℝ} {m k j : ℕ}

def constant (k : ℕ) : ℝ :=
  (2*stepConst (k-2))^((k:ℝ)/2) + 2*stepConst (k-2)

lemma constant_nonneg (k : ℕ) : 0 ≤ constant k := by
  have := step_nonneg (k-2)
  unfold constant
  positivity

lemma centered_bound (s : Finset ι) (mh : ∀ i, Measurable (H i))
    (hi : iIndepFun H P) (hz : ∀ i ∈ s, ∫ ω, H i ω ∂P = 0)
    (hp : ∀ i ∈ s, MemLp (H i) ((m+2:ℕ):ℝ≥0∞) P) :
    moment P (m+2) (addends H s) ≤
      constant (m+2) * ((squares P H s)^(((m+2:ℕ):ℝ)/2) + moments P (m+2) H s) := by
  obtain ⟨u,hu,h⟩ := common_bound s mh hi hz hp
  have hv := squares_nonneg P H s
  have hw := moments_nonneg P (m+2) H s
  have hk := step_nonneg m
  have ht : 0 ≤ 2*stepConst m := by positivity
  have h₀ : MemLp (addends H u) ((m+2:ℕ):ℝ≥0∞) P :=
    memLp_finset_sum _ (fun i e => hp i (hu e))
  have ha := absorption (mul_nonneg ht hv) h₀
  have hb : moment P (m+2) (addends H s) ≤
      (2*stepConst m*squares P H s)^(((m+2:ℕ):ℝ)/2) +
      2*stepConst m * moments P (m+2) H s := by
    linarith only [ha,h u hu,h s (Finset.Subset.refl _)]
  refine hb.trans ?_
  rw [Real.mul_rpow ht hv,constant,Nat.add_sub_cancel]
  have h₁ := mul_nonneg ht (Real.rpow_nonneg hv (((m+2:ℕ):ℝ)/2))
  have h₂ := mul_nonneg (Real.rpow_nonneg ht (((m+2:ℕ):ℝ)/2)) hw
  linarith only [h₁,h₂]

/-- Equation (A.2), with a constant depending only on the integer order. -/
theorem appendixA2 (s : Finset ι) (mh : ∀ i, Measurable (H i))
    (hi : iIndepFun H P) (hz : ∀ i ∈ s, ∫ ω, H i ω ∂P = 0)
    (hk : 2 ≤ k) (hp : ∀ i ∈ s, Integrable (fun ω => |H i ω|^k) P) :
    Integrable (fun ω => |∑ i ∈ s, H i ω|^k) P ∧
    (∀ i ∈ s, Integrable (fun ω => H i ω ^ 2) P) ∧
    (∫ ω, |∑ i ∈ s, H i ω|^k ∂P) ≤ constant k *
      ((∑ i ∈ s, ∫ ω, H i ω ^ 2 ∂P)^((k:ℝ)/2) +
        ∑ i ∈ s, ∫ ω, |H i ω|^k ∂P) := by
  have h i (e : i ∈ s) := signed_memLp (mh i) (by omega : 0 < k) (hp i e)
  refine ⟨power_integrable (memLp_finset_sum s h) le_rfl,
    fun i e => square_integrable (h i e) hk,?_⟩
  obtain ⟨a,rfl⟩ := show ∃ a, k=a+2 from ⟨k-2,by omega⟩
  exact centered_bound s mh hi hz h

#print axioms appendixA2

end
end FirstBatch.IV.Rosenthal
