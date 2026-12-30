import FirstBatch.V.Stopped

/-! # The individual expectation identities in the proof of Lemma 5.1 -/

namespace FirstBatch.V
open MeasureTheory Finset
noncomputable section
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsProbabilityMeasure μ]
variable {X Z : α → ℝ} {h M : ℝ}

theorem eq58 (c : Cost X h) (hh : 2*h ≤ M) (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    variance (stopped X Z M) (iid μ) =
      (∫ w, Z (w 0)^2 / done X M w ∂iid μ) -
      ∫ w, Z (w 0) * Z (w 1) / done X M w ∂iid μ := by
  have hm : 0 ≤ M := by linarith [c.height μ]
  have hl := two_lower c hm hh
  have q := partition μ c hm hl (fun n w => diff Z w / n)
    (fun _ => (diff_int μ hz).div_const _)
  have p := partition μ c hm hl (fun n w => Z (w 0)^2 / n)
    (fun _ => (coord_lp μ hz 0).integrable_sq.div_const _)
  have r := partition μ c hm hl (fun n w => Z (w 0) * Z (w 1) / n)
    (fun _ => (prod_int μ hz 0 1).div_const _)
  rw [stopped_var μ c hm hh mz hz,q.2,p.2,r.2,←sum_sub_distrib]
  exact sum_congr rfl fun n hn => by
    rw [integral_div,integral_div,integral_div,diff_mean μ c hm (mem_Icc.mp hn).1 hz,sub_div]

theorem eq57 (c : Cost X h) (hh : 2*h ≤ M) (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    (∫ w, stopped X Z M w^2 ∂iid μ) =
      (∫ w, Z (w 0)^2 / done X M w ∂iid μ) +
      ∫ w, (1 - 1 / (done X M w:ℝ)) * Z (w 0) * Z (w 1) ∂iid μ := by
  have hm : 0 ≤ M := by linarith [c.height μ]
  have hl := two_lower c hm hh
  have r := partition μ c hm hl (fun n w => Z (w 0) * Z (w 1) / n)
    (fun _ => (prod_int μ hz 0 1).div_const _)
  have hv := eq58 μ c hh mz hz
  have hw := unbiased μ c hm (show h ≤ M by linarith) mz (hz.integrable one_le_two)
  rw [var_eq _ (stopped_lp μ c hm hz),hw.2] at hv
  have e : (fun w => (1 - 1 / (done X M w:ℝ)) * Z (w 0) * Z (w 1)) =
      fun w => Z (w 0) * Z (w 1) - Z (w 0) * Z (w 1) / done X M w := by
    funext w
    ring
  rw [e,integral_sub (prod_int μ hz 0 1) r.1,indep_second μ mz]
  linarith

def costCorrection (X Z : α → ℝ) (M : ℝ) (w : ℕ → α) :=
  (X (w 0) + X (w 1) - 2 * X (w 2)) * (diff Z w / done X M w)
def avgTimesDiff (X Z : α → ℝ) (M : ℝ) (w : ℕ → α) :=
  spent X (done X M w) w * (diff Z w / done X M w)

theorem correction_bound (c : Cost X h) (Z : α → ℝ) (M : ℝ) (w : ℕ → α) :
    |costCorrection X Z M w| ≤ 2*h * (diff Z w / done X M w) := by
  have h₀ : 0 ≤ diff Z w / done X M w := by unfold diff; positivity
  rw [costCorrection,abs_mul,abs_of_nonneg h₀]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) h₀
  constructor <;> linarith [c.hi (w 0),c.hi (w 1),c.hi (w 2),c.lo (w 0),c.lo (w 1),c.lo (w 2)]

theorem correction_int (c : Cost X h) (hm : 0 ≤ M) (hz : MemLp Z 2 μ) :
    Integrable (costCorrection X Z M) (iid μ) := by
  let q := fun w => diff Z w / done X M w
  have iq : Integrable q (iid μ) :=
    (partition μ c hm (fun w => Nat.zero_le _) (fun n w => diff Z w / n)
      (fun _ => (diff_int μ hz).div_const _)).1
  have m : Measurable (fun w : ℕ → α => X (w 0) + X (w 1) - 2 * X (w 2)) :=
    ((c.meas.comp (measurable_pi_apply 0)).add (c.meas.comp (measurable_pi_apply 1))).sub
      (measurable_const.mul (c.meas.comp (measurable_pi_apply 2)))
  refine (iq.const_mul (2*h)).mono' (m.aestronglyMeasurable.mul iq.1) ?_
  exact Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]
    exact correction_bound c Z M w

private theorem eq510_aux (c : Cost X h) (hh : 3*h ≤ M) (hz : MemLp Z 2 μ) :
    Integrable (avgTimesDiff X Z M) (iid μ) ∧
    (∫ w, avgTimesDiff X Z M w ∂iid μ) =
      (∫ w, X (w 2) * diff Z w ∂iid μ) + ∫ w, costCorrection X Z M w ∂iid μ := by
  have hm : 0 ≤ M := by linarith [c.height μ]
  have g := fun w => c.done_three w hm hh
  have p := partition μ c hm g (weighted X Z) (weighted_int μ c hz)
  have ic := correction_int μ c hm hz
  have e : avgTimesDiff X Z M = fun w =>
      weighted X Z (done X M w) w + costCorrection X Z M w := by
    funext w
    rw [avgTimesDiff,weighted,replaced_eq X w ((show 2 ≤ 3 by decide).trans (g w)),
      costCorrection]
    ring
  rw [e,integral_add p.1 ic,p.2,total μ c hm g (cost_diff_int μ c hz 2)]
  exact ⟨p.1.add ic,congrArg (· + _) (sum_congr rfl fun n hn =>
    slice_weighted μ c hm (mem_Icc.mp hn).1 hz)⟩

theorem eq510 (c : Cost X h) (hh : 3*h ≤ M) (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    (∫ w, avgTimesDiff X Z M w ∂iid μ) =
      variance Z μ * (∫ x, X x ∂μ) + ∫ w, costCorrection X Z M w ∂iid μ := by
  rw [(eq510_aux μ c hh hz).2,mean_cost_diff μ c mz hz,mul_comm (variance Z μ)]

theorem eq512 (c : Cost X h) (hh : 2*h ≤ M) (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    |∫ w, costCorrection X Z M w ∂iid μ| ≤ 2*h * variance (stopped X Z M) (iid μ) := by
  have hm : 0 ≤ M := by linarith [c.height μ]
  have q := partition μ c hm (two_lower c hm hh) (fun n w => diff Z w / n)
    (fun _ => (diff_int μ hz).div_const _)
  rw [stopped_var _ c hm hh mz hz,←integral_const_mul,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (correction_int μ c hm hz).norm (q.1.const_mul _) ?_)
  intro w
  dsimp only
  rw [Real.norm_eq_abs]
  exact correction_bound c Z M w

theorem eq514 (c : Cost X h) (hh : 3*h ≤ M) (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    let v := variance Z μ
    let vW := variance (stopped X Z M) (iid μ)
    let c₀ := ∫ x, X x ∂μ
    let avg := ∫ w, avgTimesDiff X Z M w ∂iid μ
    v*c₀ - 2*h*vW ≤ avg ∧ avg ≤ v*c₀ + 2*h*vW := by
  have g := abs_le.mp (eq512 μ c (by linarith [c.height μ] : 2*h ≤ M) mz hz)
  dsimp only
  rw [eq510 μ c hh mz hz]
  constructor <;> linarith

theorem eq515 (c : Cost X h) (hh : 3*h ≤ M) (mz : Measurable Z) (hz : MemLp Z 2 μ) :
    let vW := variance (stopped X Z M) (iid μ)
    let avg := ∫ w, avgTimesDiff X Z M w ∂iid μ
    (M-h)*vW ≤ avg ∧ avg ≤ M*vW := by
  have hm : 0 ≤ M := by linarith [c.height μ]
  have q := partition μ c hm (fun w => c.done_three w hm hh) (fun n w => diff Z w / n)
    (fun _ => (diff_int μ hz).div_const _)
  have i := (eq510_aux μ c hh hz).1
  have p (w) : 0 ≤ diff Z w / done X M w := by unfold diff; positivity
  dsimp only
  rw [stopped_var μ c hm (by linarith [c.height μ]) mz hz,
    ←integral_const_mul,←integral_const_mul]
  exact ⟨integral_mono (q.1.const_mul _) i
    (fun w => mul_le_mul_of_nonneg_right (c.left w M).le (p w)),
    integral_mono i (q.1.const_mul _)
      (fun w => mul_le_mul_of_nonneg_right (Cost.fits (X := X) w hm) (p w))⟩

end
end FirstBatch.V
