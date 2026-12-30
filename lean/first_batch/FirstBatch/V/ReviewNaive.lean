import FirstBatch.V.ReviewRound

/-! # A witness for the warning at the end of §5.2

Take H = B = 64. With probability 1/8 the first round has T = 64
and Y = 1. With probability 1/64 this case is seen, uses the entire
budget and forces W = 8. This invalidates the variance estimate (5.17).
-/

namespace FirstBatch.V.Naive
open MeasureTheory Real
open scoped Classical unitInterval ENNReal
noncomputable section

def easy : Case := (1,0)
def hard : Case := (64,1)
def law : Measure Case :=
  ENNReal.ofReal (7/8) • Measure.dirac easy + ENNReal.ofReal (1/8) • Measure.dirac hard

instance : IsProbabilityMeasure law := by
  constructor
  simp only [law,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem law_integral (f : Case → ℝ) : (∫ x, f x ∂law) = 7/8 * f easy + 1/8 * f hard := by
  rw [law,integral_add_measure (integrable_dirac.smul_measure ENNReal.ofReal_ne_top)
    (integrable_dirac.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,integral_dirac,integral_dirac,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num)]

theorem sqrt64 : √(64:ℝ) = 8 := by
  rw [show (64:ℝ) = 8^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem truncated_moment : half 64 (marginal law) = 15/8 := by
  rw [half,marginal_integral,law_integral]
  norm_num [root,billed,hit,easy,hard,sqrt64]

theorem mean : (∫ w, raw 64 64 w ∂iid (experiment law)) = 1/8 := by
  have e := (unbiased (experiment law) (cost_bounds (show 0 < 64 by decide))
    (by norm_num : (0:ℝ) ≤ 64) (by norm_num) (meas_obs 64)
    ((obs_lp law 64).integrable one_le_two)).2
  rw [raw,e,obs_mean,lowerMean,law_integral]
  norm_num [visibleY,visible,easy,hard,outcome]

def allBudget (x : Trial) := x.1 = hard ∧ 64 ≤ patience 64 x.2

theorem allBudget_event : MeasurableSet {x : Trial | allBudget x} :=
  (measurable_fst (measurableSet_singleton hard)).inter
    (measurableSet_le measurable_const ((meas_patience 64).comp measurable_snd))

theorem allBudget_probability :
    (iid (experiment law)).real {w | allBudget (w 0)} = 1/64 := by
  let E := {x : Trial | allBudget x}
  let f := E.indicator (fun _ => (1:ℝ))
  have h : MeasurableSet E := allBudget_event
  have i : Integrable f (experiment law) := (integrable_const _).indicator h
  have e : {w : Path | allBudget (w 0)}.indicator (fun _ => (1:ℝ)) = fun w => f (w 0) := rfl
  have hh : MeasurableSet {w : Path | allBudget (w 0)} :=
    (show Measurable (fun w : Path => w 0) from measurable_pi_apply 0) h
  have g : ∫ w, f (w 0) ∂iid (experiment law) = 1/64 := by
    rw [coord_mean _ (measurable_const.indicator h),integral_prod _ i,law_integral]
    have fe (u : I) : f (easy,u) = 0 := by simp [f,E,Set.indicator,allBudget,easy,hard]
    have fh (u : I) : f (hard,u) = if 64 ≤ patience 64 u then 1 else 0 := by
      simp [f,E,Set.indicator,allBudget]
    simp only [fe,fh,patience_integral (show 0 < 64 by decide) le_rfl]
    norm_num [sqrt64]
  rw [←e,integral_indicator_const 1 hh,smul_eq_mul,mul_one] at g
  exact g

theorem exhausted (w : Path) (h : allBudget (w 0)) :
    done (cost 64) 64 w = 1 ∧ raw 64 64 w = 8 := by
  have t := h.1
  have k := le_antisymm (patience_le 64 (w 0).2) h.2
  have z : cost 64 (w 0) = 64 := by norm_num [cost,k,t,hard,billed,hit]
  have c := cost_bounds (show 0 < 64 by decide)
  have n : done (cost 64) 64 w = 1 := by
    apply (c.done_eq w (by norm_num : (0:ℝ) ≤ 64) 1).mpr
    rw [spent_succ _ 1,spent_succ _ 0,spent_zero,zero_add,z]
    exact ⟨le_rfl,by linarith [c.lo (w 1)]⟩
  refine ⟨n,?_⟩
  norm_num [raw,stopped,n,avg,spent,obs,t,hard,k,hit,outcome,sqrt64]

theorem variance_failure :
    63/64 ≤ variance (raw 64 64) (iid (experiment law)) ∧
    8 * half 64 (marginal law)^2 / 64 < variance (raw 64 64) (iid (experiment law)) := by
  let E := {w : Path | allBudget (w 0)}
  have h : MeasurableSet E :=
    (show Measurable (fun w : Path => w 0) from measurable_pi_apply 0) allBudget_event
  have i : MemLp (raw 64 64) 2 (iid (experiment law)) :=
    stopped_lp _ (cost_bounds (by decide)) (by norm_num) (obs_lp law _)
  have h₂ : 1 ≤ ∫ w, raw 64 64 w ^ 2 ∂iid (experiment law) := by
    have m : ∫ w, E.indicator (fun _ => (64:ℝ)) w ∂iid (experiment law) = 1 := by
      rw [integral_indicator_const _ h,smul_eq_mul,allBudget_probability]
      norm_num
    rw [←m]
    refine integral_mono ((integrable_const _).indicator h) i.integrable_sq ?_
    intro w
    by_cases hw : w ∈ E
    · simp [Set.indicator_of_mem hw,(exhausted w hw).2]
      norm_num
    · simpa [Set.indicator,hw] using sq_nonneg (raw 64 64 w)
  rw [var_eq _ i,mean,truncated_moment]
  constructor <;> linarith

end
end FirstBatch.V.Naive
