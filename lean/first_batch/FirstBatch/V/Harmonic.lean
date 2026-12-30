import FirstBatch.V.Patience

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

def series (m : ℕ) := ∑ i ∈ range m, (√((i:ℝ)+1))⁻¹

theorem step_root (x : ℝ) (hx : 0 ≤ x) :
    √(x+1) - √x ≤ (√(x+1))⁻¹ ∧ (√(x+1))⁻¹ ≤ 2 * (√(x+1) - √x) := by
  have a : 0 < √(x+1) := by positivity
  have b := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
  have c : 0 ≤ √(x+1) - √x := by linarith
  have e : (√(x+1)-√x) * (√(x+1)+√x) = 1 := by
    rw [mul_comm,←sq_sub_sq]
    linarith [Real.sq_sqrt hx, Real.sq_sqrt (show 0 ≤ x+1 by linarith)]
  rw [←one_div,le_div_iff₀ a,div_le_iff₀ a]
  constructor
  · linarith [mul_nonneg c (sqrt_nonneg x)]
  · linarith [mul_le_mul_of_nonneg_left b c]

/-- (4.15), including the empty sum. -/
theorem series_bounds (m : ℕ) : √(m:ℝ) ≤ series m ∧ series m ≤ 2 * √(m:ℝ) := by
  induction m with
  | zero => simp [series]
  | succ m ih =>
    have e : series (m+1) = series m + (√((m:ℝ)+1))⁻¹ := sum_range_succ _ _
    rw [e,Nat.cast_succ]
    have q := step_root m (Nat.cast_nonneg _)
    constructor <;> linarith

theorem min_succ (m K : ℕ) :
    (↑(min (m+1) K):ℝ) = ↑(min m K) + if m+1 ≤ K then 1 else 0 := by
  split_ifs with h
  · rw [min_eq_left h,min_eq_left (by omega : m ≤ K),Nat.cast_succ]
  · rw [min_eq_right (by omega : K ≤ m+1),min_eq_right (by omega : K ≤ m),add_zero]

theorem wait_integral {m H : ℕ} (h : m ≤ H) :
    (∫ u : I, (↑(min m (patience H u)) : ℝ)) = series m := by
  induction m with
  | zero => simp [series]
  | succ m ih =>
    have h1 : Integrable (fun u : I => (↑(min m (patience H u)) : ℝ)) volume :=
      bounded_int (((measurable_of_countable (fun k : ℕ => (↑(min m k):ℝ))).comp
        (meas_patience H))) (C:=(m:ℝ)) fun u => ⟨Nat.cast_nonneg _,
          by exact_mod_cast min_le_left m (patience H u)⟩
    have h2 : Integrable (fun u : I => if m+1 ≤ patience H u then (1:ℝ) else 0) volume := by
      apply bounded_int (C:=1)
      · exact Measurable.ite (measurableSet_le measurable_const (meas_patience H))
          measurable_const measurable_const
      · intro u
        split_ifs <;> norm_num
    simp only [min_succ]
    rw [integral_add h1 h2,ih (by omega),patience_integral (by omega) h,series,series,sum_range_succ]
    simp

end
end FirstBatch.V
