import FirstBatch.V.RetryMinimax

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped unitInterval ENNReal Classical

/-- The extended loss convention excludes the artificial zero of the
Bochner integral for an output with infinite second moment. -/
def rootLoss (μ : Measure α) (y : ℝ) (f : α → ℝ) : ℝ≥0∞ :=
  if Integrable (fun w => (f w-y)^2) μ then ENNReal.ofReal (rms μ f y) else ⊤

def failProb (μ : Measure α) (y r : ℝ) (f : α → ℝ) : ℝ≥0∞ :=
  μ {w | r < |f w-y|}

theorem quadratic_iff (μ : Measure α) (y : ℝ) (f : α → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Quadratic μ y r f ↔ rootLoss μ y f ≤ ENNReal.ofReal r := by
  rw [rootLoss,Quadratic]
  split_ifs with e
  · rw [and_iff_right e,ENNReal.ofReal_le_ofReal_iff hr,rms,Real.sqrt_le_iff,and_iff_right hr]
  · simp [e,not_le.mpr ENNReal.ofReal_lt_top]

theorem accurate_iff (μ : Measure α) [IsProbabilityMeasure μ] (y r : ℝ) {f : α → ℝ}
    (mf : Measurable f) {δ : ℝ} (hd : 0 ≤ δ) :
    Accurate μ y r δ f ↔ failProb μ y r f ≤ ENNReal.ofReal δ := by
  rw [failProb,ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd]
  have e : {w | r < |f w-y|} = {w | |f w-y| ≤ r}ᶜ := by ext; simp
  change _ ↔ μ.real _ ≤ _
  rw [e,measureReal_compl (meas_within mf y r),show μ.real Set.univ = 1 by simp,Accurate]
  constructor <;> intro v <;> linarith

variable {Ω : Type*} {A : Set (Ω → ℝ)} {C : (Ω → ℝ) → ℝ → Prop} {R : ℝ≥0∞}

def attainable (A : Set (Ω → ℝ)) (C : (Ω → ℝ) → ℝ → Prop) :=
  ∃ r, 0 ≤ r ∧ ∃ f ∈ A, C f r

theorem best_lb (h : attainable A C)
    (low : ∀ f ∈ A, ∀ r, 0 ≤ r → C f r → R ≤ ENNReal.ofReal r) :
    R ≤ ENNReal.ofReal (best A C) := by
  obtain ⟨r,hr,f,hf,hc⟩ := h
  have b := (low f hf r hr hc).trans_lt ENNReal.ofReal_lt_top
  have l : 0 ≤ best A C := (best_bounds hf hr hc (fun _ _ _ q _ => q)).1
  rw [ENNReal.le_ofReal_iff_toReal_le b.ne l]
  exact (best_bounds hf hr hc (fun g hg y hy e =>
    (ENNReal.le_ofReal_iff_toReal_le b.ne hy).mp (low g hg y hy e))).1

theorem best_risk_eq (h : attainable A C) (loss : (Ω → ℝ) → ℝ≥0∞)
    (e : ∀ f ∈ A, ∀ r, 0 ≤ r → (C f r ↔ loss f ≤ ENNReal.ofReal r)) :
    ENNReal.ofReal (best A C) = ⨅ f ∈ A, loss f := by
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun hf => ?_
    by_cases g : loss f = ⊤
    · rw [g]; exact le_top
    have v := (e f hf _ ENNReal.toReal_nonneg).mpr (ENNReal.ofReal_toReal g).ge
    exact (ENNReal.ofReal_le_iff_le_toReal g).mpr
      (best_bounds hf ENNReal.toReal_nonneg v (fun _ _ _ p _ => p)).2
  · exact best_lb h fun f hf r hr c => iInf_le_of_le f (iInf_le_of_le hf ((e f hf r hr).mp c))

theorem best_fail_eq (h : attainable A C) (P : (Ω → ℝ) → ℝ → Prop)
    (e : ∀ f ∈ A, ∀ r, C f r ↔ P f r) :
    ENNReal.ofReal (best A C) =
      ⨅ f ∈ A, ⨅ r : ℝ, ⨅ _ : 0 ≤ r, ⨅ _ : P f r, ENNReal.ofReal r := by
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun hf => le_iInf fun r =>
      le_iInf fun hr => le_iInf fun p => ?_
    have g := (e f hf r).mpr p
    exact ENNReal.ofReal_le_ofReal (best_bounds hf hr g (fun _ _ _ q _ => q)).2
  · exact best_lb h fun f hf r hr c => iInf_le_of_le f (iInf_le_of_le hf
      (iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le ((e f hf r).mp c) le_rfl))))

end
end FirstBatch.V
