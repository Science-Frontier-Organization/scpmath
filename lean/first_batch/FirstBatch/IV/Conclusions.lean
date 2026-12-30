import FirstBatch.IV.MainLine
import FirstBatch.IV.EndpointLaw
import FirstBatch.IV.DiscreteStats
import FirstBatch.IV.FirstPassage
import FirstBatch.IV.CLTJ1

/-! # The assertions of Theorem 1.1 gathered on the original probability space -/

open MeasureTheory Filter Topology
open scoped Classical FirstBatch.IV.Poisson

namespace FirstBatch.IV
noncomputable section

variable {b : ℕ} {μ v σ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {B : Ω → Trajectory}

def MeanEstimate (b : ℕ) (μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |(∫ ω, L (history ω) n ∂pointerLaw b) - μ*Real.sqrt n| ≤ C * (Real.log (n+2))^5

theorem mean_estimate (hb : 0 < b) (h : Grid.Absolute μ v) : MeanEstimate b (drift b μ) := by
  obtain ⟨C,hC,hc⟩ := ClockGrid.mean_error hb h
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨C*(1+1/Real.log 2)^5,by positivity,fun n => ?_⟩
  refine (hc n).2.trans ?_
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (ClockGrid.ell_pos n).le
  change 1 + Real.log (n+2) ≤ _
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (le_add_of_nonneg_left (Nat.cast_nonneg n))
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith [(one_le_div h₂).mpr h₁]

structure ForwardLaw (b : ℕ) (μ σ : ℝ) (hB : StandardBrownian Q B 1) : Prop where
  drift_pos : 0 < μ
  scale_pos : 0 < σ
  process : J1Limit atTop (pointerLaw b) (fun n ω => mainPath (history ω) μ σ n)
    Q (fun ω => sqrtLimit (B ω))
  interpolated : Tendsto (fun n => lineLaw b n μ σ) atTop (𝓝 (sqrtLaw hB))
  marginal : NormalLimit (pointerLaw b) (fun n ω => mainPath (history ω) μ σ n 1)
  moments : MomentConvergence atTop (pointerLaw b) (fun n ω => mainPath (history ω) μ σ n 1)
    Q (fun ω => B ω 1)
  strong : ∀ᵐ ω ∂pointerLaw b, Tendsto (fun n : ℕ => L (history ω) n / Real.sqrt n)
    atTop (𝓝 μ)
  expectation : MeanEstimate b μ
  variance : Tendsto (fun n : ℕ =>
    ProbabilityTheory.variance (fun ω : Sample b => L (history ω) n) (pointerLaw b) /
      (σ^2*Real.sqrt n)) atTop (𝓝 1)
  internal : NormalLimit (pointerLaw b) (fun n ω => internalValue (history ω) μ σ n)
  internal_moments : MomentConvergence atTop (pointerLaw b)
    (fun n ω => internalValue (history ω) μ σ n) Q (fun ω => B ω 1)

lemma ForwardLaw.passage (hb : 0 < b) {hB : StandardBrownian Q B 1}
    (h : ForwardLaw b μ σ hB) :
    PassageLaw hb μ σ Q (fun ω => doubleLimit (B ω)) :=
  theorem_1_2 hb h.drift_pos h.scale_pos hB h.process h.moments

lemma forward_of_uniform (hb : 0 < b) (h : Grid.Absolute μ v) (hB : StandardBrownian Q B 1)
    (hp : PathLimit (Ω := fun _ : ℕ => Sample b) (Set.Icc 0 1) atTop (fun _ => pointerLaw b)
      (fun n ω => mainPath (history ω) (drift b μ) (volatility b v) n) Q
      (fun ω => sqrtLimit (B ω))) :
    ForwardLaw b (drift b μ) (volatility b v) hB := by
  have hv := volatility_pos hb h.strict.2.2
  have hbnd := ClockGrid.log_bounds hb h
  have hm := log_moment_convergence hbnd (hB.coord 1 (by simp)) hp
  obtain ⟨_,_,h₈⟩ := hbnd 8
  have hi := internal_path hb hv hp
  have h₁ : 1 ∈ Set.Icc (0:ℝ) 1 := by simp
  have h₂ : 1 ∈ ({1} : Set ℝ) := rfl
  refine ⟨drift_pos hb h.strict.1,hv,
    Grid.path_to_j1 hp (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => mainPath_cadlag ..) hB.sqrt_paths,
    logLine_weak hB hp,normal_of_path h₁ hB hp (fun _ => measurable_main_one ..),hm,
    strong_law_of_eighth b hv h₈,mean_estimate hb h,log_variance_limit hB hm,
    normal_of_path h₂ hB hi (internalValue_measurable hb _ _),?_⟩
  apply all_moment_convergence (internalValue_measurable hb _ _) (hB.coord 1 h₁) _
    (internal_bounded hb hv hbnd)
  intro G hG
  simpa only [sqrtLimit,Real.sqrt_one,Set.preimage] using hi.eval_open h₂ hG

end
end FirstBatch.IV
