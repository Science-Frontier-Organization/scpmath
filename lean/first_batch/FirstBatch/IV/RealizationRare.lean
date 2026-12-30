import FirstBatch.IV.HistoryGap
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Analysis.Convex.Integral

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal FirstBatch.IV.Poisson

namespace FirstBatch.IV.Realization
noncomputable section

variable {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : Ω → Sample b} {μ σ v : ℝ} {ι : Type*} {l : Filter ι}
  {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} {B : Γ → Trajectory}

/-! §8.1. A quantitative interpretation of the warning about raw moments.
Choose any exponential rate between the almost sure rate and the mean rate.
Exceeding it has asymptotically zero probability. Below it, even the fraction
of any fixed positive integer raw moment tends to zero. -/

open Real Checks

variable {c : ℝ}

def exceptional (b : ℕ) (c : ℝ) (n : ℕ) : Set (Sample b) :=
  {ω | c * √(n:ℝ) ≤ L (history ω) n}

lemma exceptional_measurable (b : ℕ) (c : ℝ) (n : ℕ) :
    MeasurableSet (exceptional b c n) :=
  measurableSet_le measurable_const (measurable_L b n)

lemma exceptional_rare (hb : 0 < b) (h : Grid.Absolute μ v) (hc : drift b μ < c) :
    Tendsto (fun n => pointerLaw b (exceptional b c n)) atTop (𝓝 0) := by
  rw [← measure_empty (μ := pointerLaw b)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty (exceptional_measurable b c)
  filter_upwards [(h.forward hb Wiener.standard).strong] with ω hω
  filter_upwards [eventually_gt_atTop 0, hω.eventually (gt_mem_nhds hc)] with n hn h'
  exact iff_of_false (not_le_of_gt ((div_lt_iff₀ (by positivity : 0 < √(n:ℝ))).mp h'))
    (by simp)

lemma cutoff_ratio (hb : 0 < b) (hc : c < 2 * √b) :
    Tendsto (fun n : ℕ => exp (c * √(n:ℝ)) / meanX b n) atTop (𝓝 0) := by
  have r : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
    simp_rw [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have t := ((mean_rate hb).sub_const c).pos_mul_atTop (sub_pos.mpr hc) r
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp t).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < meanX b n := zero_lt_one.trans_le (mean_one b n)
  simp only [Function.comp_apply]
  rw [sub_mul, div_mul_cancel₀ _ (by positivity : √(n:ℝ) ≠ 0),
    neg_sub, Real.exp_sub, Real.exp_log hp]

def raw (n k : ℕ) (ω : Sample b) := (adder (history ω) n : ℝ)^k

lemma raw_integrable (b n k : ℕ) : Integrable (raw n k) (pointerLaw b) := by
  have m : Measurable (raw (b := b) n k) :=
    (measurable_of_countable (fun x : ℕ => (x:ℝ)^k)).comp (measurable_adder b n)
  refine (integrable_const ((((1+b)^n:ℕ):ℝ)^k)).mono' m.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  unfold raw
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (adder_upper _ n)) _

lemma mean_le_raw (b n k : ℕ) :
    meanX b n ^ k ≤ ∫ ω, raw n k ω ∂pointerLaw b := by
  have t : Integrable (fun ω : Sample b => (adder (history ω) n:ℝ)) (pointerLaw b) := by
    simpa using (show Integrable (fun ω : Sample b => (adder (history ω) n:ℝ)^1)
      (pointerLaw b) from raw_integrable b n 1)
  exact (convexOn_pow (𝕜:=ℝ) k).map_integral_le
    (continuous_id.pow k).continuousOn isClosed_Ici
    (ae_of_all _ fun ω => Nat.cast_nonneg (α:=ℝ) (adder (history ω) n)) t (raw_integrable b n k)

lemma ordinary_bound (b n k : ℕ) (c : ℝ) :
    (∫ ω in (exceptional b c n)ᶜ, raw n k ω ∂pointerLaw b) ≤ exp (c * √(n:ℝ)) ^ k := by
  have h := (exceptional_measurable b c n).compl
  rw [← integral_indicator h]
  refine (integral_mono ((raw_integrable b n k).indicator h)
    (integrable_const (exp (c * √(n:ℝ)) ^ k)) ?_).trans_eq (by simp)
  intro ω
  by_cases e : ω ∈ (exceptional b c n)ᶜ
  · rw [Set.indicator_of_mem e]
    have hc : L (history ω) n < c * √(n:ℝ) := lt_of_not_ge e
    have hp : 0 < (adder (history ω) n:ℝ) := by exact_mod_cast adder_pos _ _
    exact pow_le_pow_left₀ hp.le ((Real.log_lt_iff_lt_exp hp).mp hc).le k
  · rw [Set.indicator_of_not_mem e]
    positivity

lemma ordinary_vanishes (hb : 0 < b) (hc : c < 2 * √b) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n =>
      (∫ ω in (exceptional b c n)ᶜ, raw n k ω ∂pointerLaw b) /
      (∫ ω, raw n k ω ∂pointerLaw b)) atTop (𝓝 0) := by
  have t := (cutoff_ratio hb hc).pow k
  rw [zero_pow hk.ne'] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t ?_ ?_
  · intro n
    exact div_nonneg (integral_nonneg fun _ => pow_nonneg (Nat.cast_nonneg _) _)
      (integral_nonneg fun _ => pow_nonneg (Nat.cast_nonneg _) _)
  · intro n
    simp only [div_pow]
    have h : 0 < meanX b n := zero_lt_one.trans_le (mean_one b n)
    exact div_le_div₀ (by positivity) (ordinary_bound b n k c)
      (by positivity) (mean_le_raw b n k)

/-- Events of vanishing probability account for a fraction tending to one
of each positive integer raw moment. No Gaussian tail estimate is assumed. -/
theorem raw_moment_concentration (hb : 0 < b) (h : Grid.Absolute μ v)
    (hl : drift b μ < c) (hu : c < 2 * √b) :
    Tendsto (fun n => pointerLaw b (exceptional b c n)) atTop (𝓝 0) ∧
    ∀ k : ℕ, 0 < k → Tendsto (fun n =>
      (∫ ω in exceptional b c n, raw n k ω ∂pointerLaw b) /
      (∫ ω, raw n k ω ∂pointerLaw b)) atTop (𝓝 1) := by
  refine ⟨exceptional_rare hb h hl,fun k hk => ?_⟩
  have t := (ordinary_vanishes hb hu k hk).const_sub 1
  rw [sub_zero] at t
  refine t.congr fun n => ?_
  have a : 0 < meanX b n := zero_lt_one.trans_le (mean_one b n)
  have p := (pow_pos a k).trans_le (mean_le_raw b n k)
  have e := integral_add_compl (exceptional_measurable b c n) (raw_integrable b n k)
  apply sub_eq_iff_eq_add.mpr
  rw [← add_div, e, div_self p.ne']

/-- In this model the interval from which the cutoff is chosen is nonempty. -/
theorem rare_events (hb : 0 < b) :
    ∃ c : ℝ, Tendsto (fun n => pointerLaw b (exceptional b c n)) atTop (𝓝 0) ∧
      ∀ k : ℕ, 0 < k → Tendsto (fun n =>
        (∫ ω in exceptional b c n, raw n k ω ∂pointerLaw b) /
        (∫ ω, raw n k ω ∂pointerLaw b)) atTop (𝓝 1) := by
  obtain ⟨_,_,h⟩ := Grid.absolute_exist
  obtain ⟨c,hl,hu⟩ := exists_between (exponent_gap hb h).1
  exact ⟨c,raw_moment_concentration hb h hl hu⟩

end
end FirstBatch.IV.Realization
