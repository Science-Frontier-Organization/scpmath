import FirstBatch.V.Model
import FirstBatch.V.Harmonic

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

def cost (H : ℕ) (x : Trial) := (billed x.1.1 (patience H x.2) : ℝ)
def obs (H : ℕ) (x : Trial) :=
  if hit x.1.1 (patience H x.2) then √(x.1.1:ℝ) * outcome x.1 else 0
def proxy (H : ℕ) (x : Trial) :=
  if H ≤ patience H x.2 ∧ ¬ hit x.1.1 H then √(H:ℝ) else 0

/-- The record after k units of patience contains only time spent and
the value returned, if any. In particular a censored outcome is not read. -/
def record (x : Case) (k : ℕ) : ℕ × Option I :=
  (billed x.1 k,if hit x.1 k then some x.2 else none)

def decode (H k : ℕ) (r : ℕ × Option I) : ℝ × ℝ × ℝ :=
  match r.2 with
  | some y => (r.1, √(r.1:ℝ) * (y:ℝ), 0)
  | none => (r.1, 0, if k = H then √(H:ℝ) else 0)

theorem observable (H : ℕ) (x : Trial) :
    decode H (patience H x.2) (record x.1 (patience H x.2)) =
      (cost H x, obs H x, proxy H x) := by
  have hk := patience_le H x.2
  by_cases h : hit x.1.1 (patience H x.2)
  · have h' : hit x.1.1 H := ⟨h.1,h.2.trans hk⟩
    simp only [record,decode,cost,obs,proxy,billed,outcome,if_pos h,
      if_neg (show ¬(H ≤ patience H x.2 ∧ ¬hit x.1.1 H) from fun t => t.2 h')]
  · have g : (H ≤ patience H x.2 ∧ ¬hit x.1.1 H) ↔ patience H x.2 = H := by
      constructor
      · exact fun p => hk.antisymm p.1
      · intro e
        exact ⟨e.ge,e ▸ h⟩
    simp only [record,decode,cost,obs,proxy,billed,if_neg h,g]

theorem overrun_known (x : Case) (k r : ℕ) (hr : r < k) :
    r < billed x.1 k ↔ (record x r).2 = none := by
  simp only [record, billed,hit]
  split_ifs <;> simp_all
  omega

variable {H : ℕ}
@[fun_prop] theorem meas_cost (H : ℕ) : Measurable (cost H) := by
  exact (measurable_of_countable (fun p : ℕ × ℕ => (billed p.1 p.2:ℝ))).comp
    ((measurable_fst.comp measurable_fst).prodMk ((meas_patience H).comp measurable_snd))

@[fun_prop] theorem meas_obs (H : ℕ) : Measurable (obs H) := by
  have m : MeasurableSet {x : Trial | hit x.1.1 (patience H x.2)} :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (measurable_fst.comp measurable_fst) ((meas_patience H).comp measurable_snd))
  exact Measurable.ite m (((measurable_of_countable (fun n : ℕ => √(n:ℝ))).comp
    (measurable_fst.comp measurable_fst)).mul (measurable_outcome.comp measurable_fst))
    measurable_const

@[fun_prop] theorem meas_proxy (H : ℕ) : Measurable (proxy H) := by
  exact (measurable_of_countable (fun p : ℕ × ℕ =>
    if H ≤ p.2 ∧ ¬hit p.1 H then √(H:ℝ) else 0)).comp
    ((measurable_fst.comp measurable_fst).prodMk ((meas_patience H).comp measurable_snd))

theorem cost_bounds (h : 0 < H) : Cost (cost H) (H:ℝ) := by
  refine ⟨meas_cost H,fun x => ?_,fun x => ?_⟩
  · unfold cost
    exact_mod_cast show 1 ≤ billed x.1.1 (patience H x.2) from billed_pos (patience_pos h x.2) _
  · unfold cost
    exact_mod_cast (billed_le _ (patience H x.2)).trans (patience_le H x.2)

theorem obs_range (H : ℕ) (x : Trial) : 0 ≤ obs H x ∧ obs H x ≤ √(H:ℝ) := by
  unfold obs
  split_ifs with h
  · have g := outcome_range x.1
    refine ⟨mul_nonneg (sqrt_nonneg _) g.1, ?_⟩
    exact (mul_le_of_le_one_right (sqrt_nonneg _) g.2).trans
      (Real.sqrt_le_sqrt (by exact_mod_cast h.2.trans (patience_le H x.2)))
  · exact ⟨le_rfl,sqrt_nonneg _⟩

theorem proxy_range (H : ℕ) (x : Trial) : 0 ≤ proxy H x ∧ proxy H x ≤ √(H:ℝ) := by
  unfold proxy
  split_ifs <;> simp [sqrt_nonneg]

theorem obs_lp (P : Measure Case) [IsProbabilityMeasure P] (H : ℕ) :
    MemLp (obs H) 2 (experiment P) := bounded_lp (meas_obs H) (obs_range H)

theorem proxy_lp (P : Measure Case) [IsProbabilityMeasure P] (H : ℕ) :
    MemLp (proxy H) 2 (experiment P) := bounded_lp (meas_proxy H) (proxy_range H)

theorem cond_cost (H : ℕ) (x : Case) :
    (∫ u : I, cost H (x,u)) = series (billed x.1 H) := by
  have e (u : I) : cost H (x,u) = (↑(min (billed x.1 H) (patience H u)) : ℝ) := by
    rw [billed_combine _ (patience_le H u)]
    rfl
  simp only [e]
  exact wait_integral (billed_le _ _)

theorem cond_obs (H : ℕ) (x : Case) :
    (∫ u : I, obs H (x,u)) = visibleY (some H) x ∧
    (∫ u : I, obs H (x,u) ^ 2) ≤ root H x.1 := by
  by_cases h : hit x.1 H
  · have gt := h.1
    have p : 0 < √(x.1:ℝ) := by positivity
    have e (u : I) : obs H (x,u) =
        if x.1 ≤ patience H u then √(x.1:ℝ) * outcome x else 0 := by simp [obs,hit,gt]
    have e2 (u : I) : obs H (x,u)^2 =
        if x.1 ≤ patience H u then (√(x.1:ℝ) * outcome x)^2 else 0 := by
      rw [e]
      split_ifs <;> simp
    constructor
    · simp only [e,patience_integral gt h.2,visibleY,if_pos (show visible (some H) x.1 from h)]
      exact inv_mul_cancel_left₀ p.ne' _
    · simp only [e2,patience_integral gt h.2,root,billed,if_pos h]
      have y := outcome_range x
      have y2 : outcome x ^ 2 ≤ 1 := by nlinarith
      calc
        _ = √(x.1:ℝ) * outcome x^2 := by field_simp; ring
        _ ≤ _ := mul_le_of_le_one_right p.le y2
  · have e (u : I) : obs H (x,u) = 0 :=
      if_neg (fun g => h ⟨g.1,g.2.trans (patience_le H u)⟩)
    simp [e,visibleY,show ¬visible (some H) x.1 from h,(billed_root H x.1).1]

theorem cond_proxy (h : 0 < H) (x : Case) :
    (∫ u : I, proxy H (x,u)) = latent (some H) x.1 ∧
    (∫ u : I, proxy H (x,u) ^ 2) ≤ root H x.1 := by
  by_cases g : hit x.1 H
  · simp [proxy,g,latent,if_pos (show visible (some H) x.1 from g),(billed_root H x.1).1]
  · have p : 0 < √(H:ℝ) := by positivity
    have e (u : I) : proxy H (x,u)^2 =
        if H ≤ patience H u then (√(H:ℝ))^2 else 0 := by
      simp [proxy,g,ite_pow]
    constructor
    · simp [proxy,g,latent,show ¬visible (some H) x.1 from g,patience_integral h le_rfl,p.ne']
    · simp only [e,patience_integral h le_rfl,root,billed,if_neg g]
      exact le_of_eq (by field_simp)

end
end FirstBatch.V
