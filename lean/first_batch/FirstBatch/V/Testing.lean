import FirstBatch.V.Chain
import FirstBatch.V.Groups

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped Classical

def threshold (δ : ℝ) := log ((1-δ)/δ)
def divergence (δ : ℝ) := (1-2*δ) * threshold δ
def judge (A : Set α) (z : ℝ) (x : α) := if x ∈ A then z else -z

variable {δ : ℝ}

theorem threshold_pos (hd : 0 < δ) (hs : δ ≤ 1/10) : 0 ≤ threshold δ :=
  log_nonneg ((one_le_div hd).mpr (by linarith))

/-- (A.2) and the 0.7 testing constant in (A.3). -/
theorem binary_kl (hd : 0 < δ) (hs : δ ≤ 1/10) :
    divergence δ = (1-2*δ)*(confidenceLog δ + log (1-δ)) ∧
    (7/10)*confidenceLog δ ≤ divergence δ := by
  have hd1 : 0 < 1-δ := by linarith
  have e : threshold δ = confidenceLog δ + log (1-δ) := by
    rw [threshold,confidenceLog,log_div hd1.ne' hd.ne',one_div,log_inv]
    ring
  have h : (9:ℝ)/10 ≤ 1-δ := by linarith
  have q : (1-δ)⁻¹ ≤ (10:ℝ)/9 := by
    rw [←one_div,div_le_iff₀ hd1]
    linarith
  have v := log_le_sub_one_of_pos (inv_pos.mpr hd1)
  rw [Real.log_inv] at v
  constructor
  · rw [divergence,e]
  · rw [divergence]
    have p := threshold_pos hd hs
    have m := log_min hd hs
    linarith [mul_le_mul_of_nonneg_right (show 8/10 ≤ 1-2*δ by linarith) p]

theorem judge_test {A : Set α} (h : MeasurableSet A) (z : ℝ) : Test (judge A z) := by
  refine ⟨Measurable.ite h measurable_const measurable_const,|z|,fun x => ?_⟩
  unfold judge
  split_ifs <;> simp

theorem two_valued (μ : Measure α) [IsProbabilityMeasure μ]
    {A : Set α} (h : MeasurableSet A) (z w : ℝ) :
    ∫ x, (if x ∈ A then z else w) ∂μ = μ.real A*z + (1-μ.real A)*w := by
  have e : (fun x => if x ∈ A then z else w) =
      fun x => A.indicator (fun _ => z) x + Aᶜ.indicator (fun _ => w) x := by
    funext x; by_cases k : x ∈ A <;> simp [Set.indicator,k]
  rw [e,integral_add ((integrable_const _).indicator h) ((integrable_const _).indicator h.compl),
    integral_indicator_const _ h, integral_indicator_const _ h.compl,measureReal_compl h]
  simp

theorem judge_plus (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α} (h : MeasurableSet A)
    (hd : 0 < δ) (hs : δ ≤ 1/10) (p : 1-δ ≤ μ.real A) :
    divergence δ ≤ ∫ x, judge A (threshold δ) x ∂μ := by
  unfold judge
  rw [two_valued μ h,divergence]
  linarith [mul_le_mul_of_nonneg_right p (threshold_pos hd hs)]

theorem judge_minus (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α} (h : MeasurableSet A)
    (hd : 0 < δ) (hs : δ ≤ 1/10) (p : μ.real A ≤ δ) :
    ∫ x, exp (judge A (threshold δ) x) ∂μ ≤ 1 := by
  have gd : 0 < 1-δ := by linarith
  have q : exp (-(threshold δ)) ≤ exp (threshold δ) :=
    exp_le_exp.mpr (by linarith [threshold_pos hd hs])
  have e : δ*exp (threshold δ) + (1-δ)*exp (-(threshold δ)) = 1 := by
    rw [exp_neg,threshold,exp_log (div_pos gd hd),inv_div,
      mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ gd.ne']
    ring
  simp only [judge,apply_ite exp]
  rw [two_valued μ h]
  linarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr q) (sub_nonneg.mpr p)]

namespace Selection
variable {μ : Measure α} [IsProbabilityMeasure μ] {d : Tilt μ} (s : Selection d)

/-- Binary data processing in the direction needed for both lower bounds. -/
theorem testing {R : ℝ} (stop : s.Stops)
    (hK : ∀ n, (∫ w, s.sum d.K n w ∂iid μ) ≤ R)
    {A : Set (ℕ → α)} (ma : MeasurableSet A) (hd : 0 < δ) (hs : δ ≤ 1/10)
    (readA : ∀ w v, (∀ i, v i = w i ∨ v i = d.τ (w i)) →
      (∀ i ∈ s.seen w, v i = w i) → (v ∈ A ↔ w ∈ A))
    (hp : 1-δ ≤ (iid μ).real A) (hn : (iid μ).real (d.all ⁻¹' A) ≤ δ) :
    divergence δ ≤ s.relEntropy := by
  have p := judge_plus _ ma hd hs hp
  have q := judge_minus _ (d.meas_all ma) hd hs hn
  have t := judge_test ma (threshold δ)
  have r : s.Reads (judge A (threshold δ)) := by
    intro w v h e
    simp only [judge, readA w v h e]
  apply le_trans _ (s.test_le_kl stop hK t r)
  have e : (fun w => judge A (threshold δ) (d.all w)) =
      judge (d.all ⁻¹' A) (threshold δ) := by
    funext w
    simp [judge]
  simp_rw [show ∀ w, judge A (threshold δ) (d.all w) =
    judge (d.all ⁻¹' A) (threshold δ) w from congrFun e]
  linarith

end Selection

#print axioms Selection.testing

end
end FirstBatch.V
