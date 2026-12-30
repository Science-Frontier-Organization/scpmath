import FirstBatch.V.Exchange

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

variable (μ : Measure α) [IsProbabilityMeasure μ]
variable {X Z : α → ℝ} {h M : ℝ} {i j n : ℕ}

/-! Replace the first two costs in the sum by the third. On the event
N=n each term in the new sum, weighted by d, has the same integral as
X₃ d. This is (5.10) with the correction term moved to the left. -/
def replaced (X : α → ℝ) (n : ℕ) (w : ℕ → α) :=
  ∑ i ∈ range n, X (w (max i 2))

omit [MeasurableSpace α] in
theorem replaced_eq (X : α → ℝ) (w : ℕ → α) (hn : 2 ≤ n) :
    replaced X n w = spent X n w - X (w 0) - X (w 1) + 2 * X (w 2) := by
  unfold replaced spent
  induction n,hn using Nat.le_induction with
  | base => simp [sum_range_succ]; ring
  | succ n hn ih =>
    rw [sum_range_succ,sum_range_succ,ih,max_eq_left hn]
    ring

theorem replaced_bounds (c : Cost X h) (hm : 0 ≤ M) (hh : 3*h ≤ M)
    (w : ℕ → α) :
    M - 3*h ≤ replaced X (done X M w) w ∧ replaced X (done X M w) w ≤ M + 2*h := by
  have g := c.done_three w hm hh
  rw [replaced_eq X w (by omega)]
  constructor
  · linarith [c.left w M, c.hi (w 0), c.hi (w 1), c.lo (w 2)]
  · linarith [Cost.fits (X:=X) w hm,c.lo (w 0), c.lo (w 1),c.hi (w 2)]

theorem cost_diff_int (c : Cost X h) (hz : MemLp Z 2 μ) (i : ℕ) :
    Integrable (fun w => X (w i) * diff Z w) (iid μ) :=
  (diff_int μ hz).bdd_mul (c.meas.comp (measurable_pi_apply _)).aestronglyMeasurable
    ⟨h,fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (c.nonneg _)]; exact c.hi _⟩

def weighted (X Z : α → ℝ) (n : ℕ) (w : ℕ → α) :=
  replaced X n w * (diff Z w / n)

omit [MeasurableSpace α] in
theorem weighted_sum (X Z : α → ℝ) (n : ℕ) :
    weighted X Z n =
      fun w => (∑ i ∈ range n, X (w (max i 2)) * diff Z w) / n := by
  funext w
  rw [←sum_mul,weighted,replaced,mul_div_assoc]

theorem weighted_int (c : Cost X h) (hz : MemLp Z 2 μ) (n : ℕ) :
    Integrable (weighted X Z n) (iid μ) := by
  rw [weighted_sum]
  exact (integrable_finset_sum (range n)
    (fun i _ => cost_diff_int μ c hz (max i 2))).div_const _

theorem slice_weighted (c : Cost X h) (hm : 0 ≤ M) (hn : 3 ≤ n) (hz : MemLp Z 2 μ) :
    ∫ w, weighted X Z n w ∂slice μ X M n =
      ∫ w, X (w 2) * diff Z w ∂slice μ X M n := by
  have ts (i : ℕ) (hi : i ∈ range n) :
      (∫ w, X (w (max i 2)) * diff Z w ∂slice μ X M n) =
        ∫ w, X (w 2) * diff Z w ∂slice μ X M n := by
    apply mem_range.mp at hi
    have h2 : 2 < n := hn
    have h3 : max i 2 < n := by omega
    have h0 : 0 ≠ max i 2 := by omega
    have h1 : 1 ≠ max i 2 := by omega
    simpa [diff,swap,Equiv.swap_apply_def,h0,h1] using
      transpose μ c hm h2 h3 (fun w => X (w 2) * diff Z w)
  rw [weighted_sum,integral_div,integral_finset_sum (range n)
    (fun i _ => (cost_diff_int μ c hz (max i 2)).restrict),
    sum_congr rfl ts,sum_const,card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast show n ≠ 0 by omega)

theorem weighted_mean (c : Cost X h) (hm : 0 ≤ M) (hh : 3*h ≤ M) (hz : MemLp Z 2 μ) :
    (M - 3*h) * (∫ w, diff Z w / done X M w ∂iid μ) ≤
        (∫ w, X (w 2) * diff Z w ∂iid μ) ∧
    (∫ w, X (w 2) * diff Z w ∂iid μ) ≤
        (M + 2*h) * (∫ w, diff Z w / done X M w ∂iid μ) := by
  have g := fun w => c.done_three w hm hh
  have p := partition μ c hm g (weighted X Z) (weighted_int μ c hz)
  have q := partition μ c hm g (fun n w => diff Z w / n)
    (fun n => (diff_int μ hz).div_const _)
  have e : (∫ w, X (w 2) * diff Z w ∂iid μ) =
      ∫ w, weighted X Z (done X M w) w ∂iid μ := by
    rw [p.2,total μ c hm g (cost_diff_int μ c hz 2)]
    exact sum_congr rfl fun n hn => (slice_weighted μ c hm (mem_Icc.mp hn).1 hz).symm
  rw [e,←integral_const_mul,←integral_const_mul]
  have pos (w : ℕ → α) : 0 ≤ diff Z w / done X M w := by unfold diff; positivity
  exact ⟨integral_mono (q.1.const_mul _) p.1 (fun w =>
      mul_le_mul_of_nonneg_right (replaced_bounds c hm hh w).1 (pos w)),
    integral_mono p.1 (q.1.const_mul _) (fun w =>
      mul_le_mul_of_nonneg_right (replaced_bounds c hm hh w).2 (pos w))⟩

end
end FirstBatch.V
