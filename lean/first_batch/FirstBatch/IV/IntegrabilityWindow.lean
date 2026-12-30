import FirstBatch.IV.Integrability

namespace FirstBatch.IV.Poisson.Integrability
open MeasureTheory ProbabilityTheory Real PPP
open scoped ENNReal NNReal
noncomputable section


lemma pos_infinite : ¬ Integrable (fun k => max (product k) 0) (poissonMeasure 1) := by
  apply divergence _ (fun _ => le_max_right _ _) 2 (by decide) (by decide)
  intro j
  have a : (2*j+2) % 2 = 0 := by omega
  simp only [product,signed,if_pos a,max_eq_left (mul_nonneg (Nat.cast_nonneg _) (nonneg _))]

lemma neg_infinite : ¬ Integrable (fun k => max (-product k) 0) (poissonMeasure 1) := by
  apply divergence _ (fun _ => le_max_right _ _) 1 (by decide) (by decide)
  intro j
  have a : (2*j+1) % 2 ≠ 0 := by omega
  simp only [product,signed,if_neg a,mul_neg,neg_neg,
    max_eq_left (mul_nonneg (Nat.cast_nonneg _) (nonneg _))]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud}

omit [IsProbabilityMeasure P] in
lemma infinite {N : Ω → ℕ} (m : Measurable N) (law : P.map N = poissonMeasure 1)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (bad : ¬ Integrable f (poissonMeasure 1)) :
    (∫⁻ ω, ENNReal.ofReal (f (N ω)) ∂P) = ⊤ := by
  by_contra hn
  apply bad
  rw [← law,integrable_map_measure (measurable_of_countable _).aestronglyMeasurable m.aemeasurable]
  refine ⟨((measurable_of_countable f).comp m).aestronglyMeasurable,?_⟩
  have h0 : (0:Ω → ℝ) ≤ᵐ[P] f ∘ N := ae_of_all _ (fun ω => hf (N ω))
  exact (hasFiniteIntegral_iff_ofReal h0).mpr (lt_top_iff_ne_top.mpr hn)

def unitWindow := wedge 0 (Real.sqrt 2)
def points (A : ℕ → Ω → Cloud) (ω : Ω) := countIn unitWindow (A 2 ω)

lemma unitWindow_area : volume unitWindow = 1 := by
  unfold unitWindow
  rw [wedge_area (Real.sqrt_nonneg _), sub_zero, Real.sq_sqrt (by norm_num)]
  norm_num

/-- In the paper's own planar process, H is a measurable function of just
one count, of mean one. Both sides of the signed decomposition of H·Π(A)
have infinite integral. Hence even an extended signed expectation is missing. -/
theorem counterexample (h : Process P A volume) :
    ∃ H : Ω → ℝ, H = signed ∘ points A ∧ Integrable H P ∧
      (∫⁻ ω, ENNReal.ofReal (max ((points A ω:ℝ) * H ω) 0) ∂P) = ⊤ ∧
      (∫⁻ ω, ENNReal.ofReal (max (-((points A ω:ℝ) * H ω)) 0) ∂P) = ⊤ := by
  have mD : MeasurableSet unitWindow := wedge_measurable _ _
  have hD : unitWindow ⊆ triangle 2 := by
    apply wedge_subset le_rfl
    norm_num
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have m : Measurable (points A) := h.count_measurable mD hD
  have law : P.map (points A) = poissonMeasure 1 := by
    have e := h.count_law intensity_volume mD hD
    rw [unitWindow_area, ENNReal.toNNReal_one] at e
    exact e
  refine ⟨_,rfl,?_,infinite m law (fun _ => le_max_right _ _) pos_infinite,
    infinite m law (fun _ => le_max_right _ _) neg_infinite⟩
  rw [← integrable_map_measure (measurable_of_countable _).aestronglyMeasurable m.aemeasurable,
    law]
  exact signed_integrable

#print axioms counterexample
end
end FirstBatch.IV.Poisson.Integrability
