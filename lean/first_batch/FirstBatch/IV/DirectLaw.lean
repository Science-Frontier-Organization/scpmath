import FirstBatch.IV.CoupledMean
import FirstBatch.IV.MarkedGlue
import FirstBatch.IV.PPPTiltRates

/-! # Sections 3–7 along the real-time Poisson and marked-slot route

This proof takes the slope estimates from the continuous cut recursion,
strictness from the continuous add-one and entropy bounds, the functional
CLT from Proposition 4.1 and the all-prefix bound from the marked-slot
coupling. The same family of joint measures is used for the path limit,
all endpoint moments and the expectation estimate.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV

noncomputable section
open Poisson ClockGrid

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : ℕ → Ω → Cloud} {B : Γ → Trajectory}
    {b : ℕ} {μ v : ℝ} {T : ℕ → Measure (Sample b × Ω)}

theorem UniformCouplings.full (h : UniformCouplings b P A T)
    (a : Process P A volume) (r : Rates P A μ v) (hb : 0 < b) (hμ : 0 < μ) (hv : 0 < v)
    (hB : StandardBrownian Q B 1)
    (hc : PathLimit Grid.interval atTop (fun _ : ℕ => P)
      (clockRead A μ v b forwardScale) Q (fun ω => sqrtLimit (B ω))) :
    FullLaw hb (drift b μ) (volatility b v) hB := by
  have hp := h.transfer a hμ.le hv hb hc
  have hs := volatility_pos hb hv
  have hu := h.equation611 a r hb hμ.le hv
  have hm := log_moment_convergence hu (hB.coord 1 (by simp)) hp
  obtain ⟨_,_,h₈⟩ := hu 8
  have hi := internal_path hb hs hp
  have h₁ : 1 ∈ Set.Icc (0:ℝ) 1 := by simp
  have h₂ : 1 ∈ ({1} : Set ℝ) := rfl
  have hf : ForwardLaw b (drift b μ) (volatility b v) hB := by
    refine ⟨drift_pos hb hμ,hs,
      Grid.path_to_j1 hp (Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => mainPath_cadlag ..) hB.sqrt_paths,
      logLine_weak hB hp,normal_of_path h₁ hB hp (fun _ => measurable_main_one ..),hm,
      strong_law_of_eighth b hs h₈,h.mean_estimate a r hb hμ.le,log_variance_limit hB hm,
      normal_of_path h₂ hB hi (internalValue_measurable hb _ _),?_⟩
    apply all_moment_convergence (internalValue_measurable hb _ _) (hB.coord 1 h₁) _
      (internal_bounded hb hs hu)
    intro G hG
    simpa only [sqrtLimit,Real.sqrt_one,Set.preimage] using hi.eval_open h₂ hG
  exact ⟨hf,hf.passage hb,hf.weak_J1,(hf.passage hb).weak_J1⟩

theorem Poisson.Process.marked_full (a : Process P A volume)
    (r : Rates P A μ v) (hb : 0 < b) (hB : StandardBrownian Q B 1) :
    ∃ T : ℕ → Measure (Sample b × Ω), UniformCouplings b P A T ∧
      (∀ n p, eLpNorm (discrepancy b n A) p (T n) =
        eLpNorm (Marked.sampleError b n) p (Marked.joint b n)) ∧
      FullLaw hb (drift b μ) (volatility b v) hB := by
  obtain ⟨T,hT,he⟩ := Marked.prescribed a hb
  have hl := a.lambda_lower r
  have hμ : 0 < μ := (mul_pos (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by norm_num : -(1/2:ℝ) < 0))) (Real.log_pos (by norm_num))).trans_le hl
  have hv := (AddOne.strict a r).1
  have hc := a.clock_limit (a.rates_iff.mp r) hB hb forwardScale_limit
  exact ⟨T,hT,he,hT.full a r hb hμ hv hB hc⟩

/-- An unconditional joint theorem proved via the continuous cut, the
exact marked-slot construction and the real-clock transfer. -/
theorem marked_logarithmic_invariance_and_first_passage :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : ℕ → Ω → Cloud) (μ v : ℝ),
      Process P A volume ∧ Rates P A μ v ∧ 0 < μ ∧ μ < 1 ∧ 0 < v ∧
      StandardBrownian Wiener.law Wiener.path 1 ∧
      (∀ t : ℝ, 1 ≤ t → 0 ≤ μ*t - m P A t ∧ μ*t - m P A t ≤ 129 ∧
        |V P A t - v*t| ≤ 21000 * Real.sqrt t) ∧
      ∀ b : ℕ, ∀ hb : 0 < b, drift b μ = 2 * μ * Real.sqrt b ∧
        (volatility b v)^2 = 2 * v * Real.sqrt b ∧
        ∃ T : ℕ → Measure (Sample b × Ω), UniformCouplings b P A T ∧
          (∀ n p, eLpNorm (discrepancy b n A) p (T n) =
            eLpNorm (Marked.sampleError b n) p (Marked.joint b n)) ∧
          FullLaw hb (drift b μ) (volatility b v) Wiener.standard := by
  obtain ⟨Ω,mΩ,P,A,hP,h⟩ := process_exists
  obtain ⟨μ,v,hμ,_,r,hd,_⟩ := h.continuous_lemma32
  obtain ⟨hv,hu⟩ := AddOne.strict h r
  exact ⟨Ω,mΩ,P,hP,A,μ,v,h,r,hμ,hu,hv,Wiener.standard,hd,
    fun b hb => ⟨drift_eq _ _,volatility_sq _ hv.le,h.marked_full r hb Wiener.standard⟩⟩

end
end FirstBatch.IV
