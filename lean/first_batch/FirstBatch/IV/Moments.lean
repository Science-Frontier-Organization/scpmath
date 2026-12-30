import FirstBatch.IV.WeakLaw
import FirstBatch.IV.TailMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Moment convergence at fixed times

Both signed integer powers and absolute powers of arbitrary nonnegative
real order are treated. The argument uses the actual pointer law.
-/

open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace FirstBatch.IV
noncomputable section

variable {ι Γ Ω : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {P : Measure Γ} {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Γ → ℝ} {Y : Ω → ℝ}

def BoundedMoments (l : Filter ι) (P : Measure Γ) (X : ι → Γ → ℝ) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, ∀ᶠ i in l, Integrable (fun ω => |X i ω|^p) P ∧
    (∫ ω, |X i ω|^p ∂P) ≤ C

def MomentConvergence (l : Filter ι) (P : Measure Γ) (X : ι → Γ → ℝ)
    (Q : Measure Ω) (Y : Ω → ℝ) : Prop :=
  (∀ p : ℕ, Tendsto (fun i => ∫ ω, (X i ω)^p ∂P) l (𝓝 (∫ ω, (Y ω)^p ∂Q))) ∧
  (∀ r : ℝ, 0 ≤ r →
    Tendsto (fun i => ∫ ω, |X i ω|^r ∂P) l (𝓝 (∫ ω, |Y ω|^r ∂Q)))

theorem observable_convergence (hx : ∀ i, Measurable (X i)) (hy : Measurable Y)
    (h : ∀ G, IsOpen G → Q (Y ⁻¹' G) ≤ liminf (fun i => P (X i ⁻¹' G)) l)
    (hm : BoundedMoments l P X) {f : ℝ → ℝ} (hf : Continuous f)
    (p : ℕ) (hb : ∀ x, (f x)^2 ≤ 1 + |x|^p) :
    Tendsto (fun i => ∫ ω, f (X i ω) ∂P) l (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
  obtain ⟨C,hC⟩ := hm p
  haveI : ∀ i, IsProbabilityMeasure (P.map (X i)) :=
    fun i => isProbabilityMeasure_map (hx i).aemeasurable
  haveI : IsProbabilityMeasure (Q.map Y) := isProbabilityMeasure_map hy.aemeasurable
  have ho : ∀ G, IsOpen G → (Q.map Y) G ≤ liminf (fun i => (P.map (X i)) G) l := by
    intro G hg
    rw [Measure.map_apply hy hg.measurableSet]
    simp_rw [fun i => Measure.map_apply (hx i) hg.measurableSet (μ := P)]
    exact h G hg
  have hu : ∀ᶠ i in l, Integrable (fun x => f x ^ 2) (P.map (X i)) ∧
      (∫ x, f x ^ 2 ∂P.map (X i)) ≤ 1+C := by
    filter_upwards [hC] with i hi
    have hi' := (integrable_const (μ := P) (1:ℝ)).add hi.1
    rw [integrable_map_measure (hf.pow 2).aestronglyMeasurable (hx i).aemeasurable,
      integral_map (hx i).aemeasurable (hf.pow 2).aestronglyMeasurable]
    constructor
    · apply hi'.mono' (((hf.pow 2).measurable.comp (hx i)).aestronglyMeasurable)
      apply ae_of_all
      intro ω
      change ‖f (X i ω)^2‖ ≤ 1 + |X i ω|^p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hb _
    · apply (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi'
        (ae_of_all _ fun ω => hb (X i ω))).trans
      rw [integral_add' (integrable_const _) hi.1, integral_const, measureReal_univ_eq_one,
        one_smul]
      exact add_le_add_left hi.2 _
  have hv := continuous_moment_limit hf ho hu
  simp_rw [fun i => integral_map (hx i).aemeasurable hf.aestronglyMeasurable (μ := P),
    integral_map hy.aemeasurable hf.aestronglyMeasurable (μ := Q)] at hv
  exact hv

theorem all_moment_convergence (hx : ∀ i, Measurable (X i)) (hy : Measurable Y)
    (h : ∀ G, IsOpen G → Q (Y ⁻¹' G) ≤ liminf (fun i => P (X i ⁻¹' G)) l)
    (hm : BoundedMoments l P X) : MomentConvergence l P X Q Y := by
  constructor
  · intro p
    apply observable_convergence hx hy h hm (continuous_id.pow p) (p*2)
    intro x
    change (x^p)^2 ≤ _
    rw [pow_mul, ← abs_pow, sq_abs]
    linarith
  · intro r hr
    apply observable_convergence hx hy h hm
      ((Real.continuous_rpow_const hr).comp continuous_abs) ⌈r*2⌉₊
    intro x
    change (|x|^r)^2 ≤ _
    rw [← Real.rpow_mul_natCast (abs_nonneg x)]
    push_cast
    rcases le_total |x| 1 with hx'|hx'
    · exact (Real.rpow_le_one (abs_nonneg x) hx' (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le zero_le_one
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx' (Nat.le_ceil _)

variable {b : ℕ} {μ σ : ℝ} {B : Ω → Trajectory}

lemma log_bounded_moments (h : LogMomentBounds b μ σ) :
    BoundedMoments atTop (pointerLaw b)
      (fun (n : ℕ) ω => mainPath (history ω) μ σ n 1) := by
  intro p
  obtain ⟨C,_,hg⟩ := h p
  exact ⟨C,(eventually_gt_atTop 0).mono fun n hn =>
    ⟨mainPath_integrable b n μ σ (fun x => |x|^p), hg n hn⟩⟩

lemma passage_bounded_moments (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (h : LogMomentBounds b μ σ) :
    BoundedMoments atTop (pointerLaw b)
      (fun (a : ℝ) ω => arrival (history ω) hb μ σ a 1) := by
  intro p
  obtain ⟨C,_,hg⟩ := arrival_moments hb hμ hσ h p
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ)] with a ha
  refine ⟨?_,hg a ha⟩
  simp only [arrival, mul_one, one_pow]
  exact passage_integrable hb (μ*a) fun n => |μ * ((n:ℝ)-a^2)/(2*σ*a*Real.sqrt a)|^p

lemma measurable_main_one (b n : ℕ) (μ σ : ℝ) :
    Measurable (fun ω : Sample b => mainPath (history ω) μ σ n 1) := by
  simp_rw [mainPath_one,L]
  exact (measurable_of_countable
    (fun k : ℕ => (Real.log k - μ * Real.sqrt n)/(σ * fourthRoot n))).comp
      (measurable_adder b n)

lemma measurable_arrival_one (hb : 0 < b) (a μ σ : ℝ) :
    Measurable (fun ω : Sample b => arrival (history ω) hb μ σ a 1) := by
  simp only [arrival, mul_one, one_pow]
  exact (measurable_of_countable
    (fun k : ℕ => μ * ((k:ℝ)-a^2)/(2*σ*a*Real.sqrt a))).comp (measurable_passage hb _)

/-- Time-one moments in Theorem 1.1, conditional on (1.4) and (6.11). -/
theorem log_moment_convergence (hm : LogMomentBounds b μ σ)
    (hY : Measurable (fun ω => B ω 1))
    (h : PathLimit (Ω := fun _ : ℕ => Sample b) (Set.Icc 0 1) atTop (fun _ => pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n) Q (fun ω => sqrtLimit (B ω))) :
    MomentConvergence atTop (pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n 1) Q (fun ω => B ω 1) := by
  apply all_moment_convergence (fun n => measurable_main_one b n μ σ) hY _ (log_bounded_moments hm)
  intro G hg
  simpa [sqrtLimit,Set.preimage] using h.eval_open (t := 1) (by simp) hg

/-- Time-one moments in Theorem 1.2, conditional only on the forward
process and logarithm moment bounds, with the passage tails proved above. -/
theorem passage_moment_convergence (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hm : LogMomentBounds b μ σ) (hc : ∀ᵐ ω ∂Q, ContinuousOn (B ω) (Set.Icc 0 1))
    (hY : Measurable (fun ω => inverseLimit (doubleLimit (B ω)) 1))
    (h : PathLimit (Ω := fun _ : ℕ => Sample b) (Set.Icc 0 1) atTop (fun _ => pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n) Q (fun ω => sqrtLimit (B ω))) :
    MomentConvergence atTop (pointerLaw b)
      (fun a ω => arrival (history ω) hb μ σ a 1) Q
      (fun ω => inverseLimit (doubleLimit (B ω)) 1) := by
  apply all_moment_convergence (fun a => measurable_arrival_one hb a μ σ) hY _
    (passage_bounded_moments hb hμ hσ hm)
  exact fun _ hg => (mainPath_to_passage hb hμ hσ hc h).eval_open (by simp) hg

end
end FirstBatch.IV
