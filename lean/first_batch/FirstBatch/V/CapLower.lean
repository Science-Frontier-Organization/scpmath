import FirstBatch.V.Purchase

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
variable {D : Cap} {f : Path → ℝ} {r δ : ℝ}

theorem indistinguishable_hp (μ : Measure α) [IsProbabilityMeasure μ] {Y : α → ℝ}
    (m : Measurable Y) {u : ℝ} (hδ : δ < 1/2)
    (h : Accurate μ 0 r δ Y) (g : Accurate μ u r δ Y) : u/2 ≤ r := by
  by_contra! no
  have p : 1-δ ≤ μ.real {x | |Y x - 0| ≤ r}ᶜ := by
    refine g.trans (measureReal_mono ?_)
    intro x hx h'
    have b : |Y x - u| ≤ r := hx
    have c : |Y x - 0| ≤ r := h'
    rw [abs_le] at b c
    linarith
  rw [measureReal_compl (meas_within m 0 r)] at p
  have v : μ.real Set.univ = 1 := by simp
  unfold Accurate at h
  linarith

theorem indistinguishable_rms (μ : Measure α) [IsProbabilityMeasure μ] {Y : α → ℝ}
    {u : ℝ} (hr : 0 ≤ r) (h : Quadratic μ 0 r Y) (g : Quadratic μ u r Y) : u/2 ≤ r := by
  have e : (∫ _ : α, u^2/2 ∂μ) ≤ ∫ x, (Y x - 0)^2 + (Y x-u)^2 ∂μ := by
    apply integral_mono (integrable_const _) (h.1.add g.1)
    intro x
    change u^2/2 ≤ (Y x - 0)^2 + (Y x-u)^2
    nlinarith [sq_nonneg (2*Y x-u)]
  rw [integral_add h.1 g.1] at e
  have i : (∫ _ : α, u^2/2 ∂μ) = u^2/2 := by simp
  apply le_of_sq_le_sq _ hr
  linarith [h.2,g.2]

namespace Purchase
variable (p : Purchase D f) {F : Measure ℕ} [IsProbabilityMeasure F]
include p

theorem cap_hp (hδ : δ < 1/2) (h : UniformHP F f r δ) : mass D F / 2 ≤ r := by
  have k (y : I) : Accurate (dataLaw (blank F)) ((y:ℝ)*mass D F) r δ f := by
    have g := within_push (tail_law D (blank F) y) p.measurable
      (h _ (by simp))
    simpa only [p.tail_blind, completion_mean,blank_lower,blank_time,zero_add] using g
  exact indistinguishable_hp _ p.measurable hδ (by simpa using k 0) (by simpa using k 1)

theorem cap_rms (hr : 0 ≤ r) (h : UniformRMS F f r) : mass D F / 2 ≤ r := by
  have k (y : I) : Quadratic (dataLaw (blank F)) ((y:ℝ)*mass D F) r f := by
    have g := quadratic_push (tail_law D (blank F) y) p.measurable
      (h _ (by simp))
    simpa only [p.tail_blind,completion_mean,blank_lower,blank_time,zero_add] using g
  exact indistinguishable_rms _ hr (by simpa using k 0) (by simpa using k 1)

theorem proposition32 (hs : δ ≤ 1/10) (hr : 0 ≤ r) :
    (UniformHP F f r δ → mass D F / 2 ≤ r) ∧
    (UniformRMS F f r → mass D F / 2 ≤ r) :=
  ⟨p.cap_hp (by linarith),p.cap_rms hr⟩
end Purchase

#print axioms Purchase.proposition32

end
end FirstBatch.V
