import FirstBatch.V.Tally

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real Topology
open scoped Classical
variable {μ : Measure α} {d : Tilt μ}
namespace Selection
variable (s : Selection d)

theorem reads_sum (f : α → ℝ) (n : ℕ) : s.Reads (s.sum f n) := by
  intro w v h e
  rw [s.sum_eq,s.sum_eq,s.stable w v h e]
  exact sum_congr rfl fun i hi => congrArg f (e i (mem_filter.mp hi).2)

def dual (H : ℝ) (n : ℕ) (w : ℕ → α) :=
  if w ∈ s.covered n then s.sum d.L n w else -H

theorem reads_dual (H : ℝ) (n : ℕ) : s.Reads (s.dual H n) := by
  intro w v h e
  have q : v ∈ s.covered n ↔ w ∈ s.covered n := by
    simp only [covered,Set.mem_setOf_eq,s.stable w v h e]
  simp only [dual,q,s.reads_sum d.L n w v h e]

theorem test_dual (H : ℝ) (n : ℕ) : Test (s.dual H n) := by
  obtain ⟨m,C,hC⟩ := s.test_sum d.testL n
  refine ⟨Measurable.ite (s.meas_covered n) m measurable_const,max C |H|,fun w => ?_⟩
  unfold dual
  split_ifs
  · exact (hC w).trans (le_max_left _ _)
  · rw [abs_neg]; exact le_max_right ..

variable [IsProbabilityMeasure μ]

theorem dual_limit (hs : s.Stops) (H : ℝ) :
    Tendsto (fun n => ∫ w, s.dual H n w ∂iid μ) atTop
      (𝓝 (∫ w, s.tally d.K w ∂iid μ)) := by
  rw [←s.tally_center hs]
  obtain ⟨T,t,e⟩ := hs
  obtain ⟨C,c⟩ := d.testL.bound
  refine tendsto_integral_of_dominated_convergence (fun w => T w*|C| + |H|)
    (fun n => (s.test_dual H n).meas.aestronglyMeasurable)
    ((t.mul_const _).add (integrable_const _)) ?_ ?_
  · intro n
    filter_upwards [e] with w hw
    have h := s.tally_bound c hw.1 hw.2
    rw [Real.norm_eq_abs,dual]
    split_ifs with a
    · rw [s.tally_agrees d.L a]; exact h.trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [abs_neg]; exact le_add_of_nonneg_left ((abs_nonneg _).trans h)
  · filter_upwards [e] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [s.eventually_covered hw.1] with n hn
    rw [dual,if_pos hn,s.tally_agrees d.L hn]

theorem dual_exponential (H : ℝ) (n : ℕ) :
    (∫ w, exp (s.dual H n (d.all w)) ∂iid μ) ≤ 1 + exp (-H) := by
  let g (w) := exp (s.sum d.L n w)
  let t := (s.test_sum d.testL n).exponential
  have r : s.Reads g := fun w v a e => congrArg exp (s.reads_sum d.L n w v a e)
  have c : (∫ w, (s.covered n).indicator g (d.all w) ∂iid μ) ≤ 1 := by
    rw [←s.cover_change n t r]
    have e (w : ℕ → α) : exp (-s.sum d.L n w) * exp (s.sum d.L n w) = 1 := by
      rw [←exp_add,neg_add_cancel,exp_zero]
    simp only [e,integral_indicator_const _ (s.meas_covered n),smul_eq_mul,mul_one]
    exact (measureReal_mono (μ:=iid μ) (Set.subset_univ _)).trans_eq (by simp)
  have i := (t.on_set (s.meas_covered n)).comp d.meas_all
  refine (integral_mono (((s.test_dual H n).exponential.comp d.meas_all).int _)
    ((i.int _).add (integrable_const (exp (-H)))) ?_).trans ?_
  · intro w
    dsimp only [dual,Pi.add_apply]
    by_cases h : d.all w ∈ s.covered n
    · rw [if_pos h,Set.indicator_of_mem h]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [if_neg h,Set.indicator_of_not_mem h,zero_add]
  · simp only [Pi.add_apply]
    rw [integral_add (i.int _) (integrable_const _)]
    exact add_le_add c (by simp)

/-- Exact stopped chain rule. No assumption that the realised log
likelihood is nonnegative or that the two stopped laws have bounded
likelihood ratio. A fixed penalty on the uncovered event is sent to
infinity only after removing the index cutoff. -/
theorem exact_chain (hs : s.Stops) (hk : ∀ x, 0 ≤ d.K x) :
    s.relEntropy = ∫ w, s.tally d.K w ∂iid μ := by
  have b := s.charge_bound hs hk
  refine le_antisymm (s.chain hs b) ?_
  have u (H : ℝ) : (∫ w, s.tally d.K w ∂iid μ) - exp (-H) ≤ s.relEntropy := by
    apply le_of_tendsto ((s.dual_limit hs H).sub_const _)
    apply Eventually.of_forall
    intro n
    linarith only [s.test_le_kl hs b (s.test_dual H n) (s.reads_dual H n),
      s.dual_exponential H n]
  have l := Real.tendsto_exp_neg_atTop_nhds_zero.const_sub
    (∫ w, s.tally d.K w ∂iid μ)
  rw [sub_zero] at l
  exact le_of_tendsto l (Eventually.of_forall u)

#print axioms exact_chain
end Selection

end
end FirstBatch.V
