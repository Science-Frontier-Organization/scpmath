import FirstBatch.V.RetryAttempt

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

open Topology
namespace Policy

variable {f : History → ℝ} (a : Policy f) {B : ℝ}

theorem debit_sum (w : History) (c : ℝ) (i n : ℕ) :
    ∑ j ∈ range n, a.debit c i (j+1) w = (min n (a.effort w i) : ℕ) * c := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ,h]
    by_cases v : n+1 ≤ a.effort w i
    · rw [debit,Set.indicator_of_mem (show w ∈ a.attempts i (n+1) from v),
        min_eq_left (show n ≤ a.effort w i by omega),min_eq_left v]
      push_cast
      ring
    · rw [debit,Set.indicator_of_not_mem (show w ∉ a.attempts i (n+1) from v),
        min_eq_right (by omega : a.effort w i ≤ n),min_eq_right (by omega : a.effort w i ≤ n+1),
        add_zero]

variable (κ : Kernel I ℕ) [IsMarkovKernel κ] (ν : Measure I) [IsProbabilityMeasure ν]
  (p : Profile I)

def income (i : ℕ) :=
  {w | i ∈ a.seen w}.indicator (fun w => (signs κ ν p).K (w i))

theorem test_income (i : ℕ) : Test (a.income κ ν p i) :=
  ((signs κ ν p).testK.comp (measurable_pi_apply i)).on_set (a.inspect i)

theorem info_sum (w : History) (i n : ℕ) :
    ∑ j ∈ range n, a.info κ ν p i (j+1) w =
    if delay w i ≤ n then a.income κ ν p i w else 0 := by
  by_cases h : i ∈ a.seen w ∧ delay w i ≤ n
  · have t : hit (delay w i) (a.effort w i) := h.1
    have l := t.1
    have r := h.2
    have e : delay w i - 1 + 1 = delay w i := by omega
    rw [if_pos h.2,sum_eq_single_of_mem (delay w i - 1) (mem_range.mpr (by omega))]
    · rw [e,info,income,Set.indicator_of_mem (show w ∈ a.first i (delay w i) from
        ⟨rfl,t.2⟩),Set.indicator_of_mem (show w ∈ {w | i ∈ a.seen w} from h.1)]
    · intro j _ g
      apply Set.indicator_of_not_mem
      intro u
      have q : delay w i = j + 1 := u.1
      omega
  · have z : ∀ j ∈ range n, a.info κ ν p i (j+1) w = 0 := by
      intro j hj
      apply Set.indicator_of_not_mem
      intro u
      have q : delay w i = j + 1 := u.1
      have e : j+1 ≤ a.effort w i := u.2
      have l := mem_range.mp hj
      exact h ⟨show hit (delay w i) (a.effort w i) by unfold hit; omega,by omega⟩
    rw [sum_eq_zero z]
    split_ifs with g
    · rw [income,Set.indicator_of_not_mem (show w ∉ {w | i ∈ a.seen w} from
        fun v => h ⟨v,g⟩)]
    · rfl

theorem info_lim (i : ℕ) :
    Tendsto (fun n => ∫ w, ∑ j ∈ range n, a.info κ ν p i (j+1) w ∂experiment κ (p.law ν))
      atTop (𝓝 (∫ w, a.income κ ν p i w ∂experiment κ (p.law ν))) := by
  obtain ⟨C,hC⟩ := (a.test_income κ ν p i).bound
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n =>
    (Test.sum (range n) (z:=fun j => a.info κ ν p i (j+1))
      (fun j => a.test_info κ ν p i (j+1))).meas.aestronglyMeasurable)
      (integrable_const _) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,a.info_sum]
    split_ifs
    · exact hC w
    · rw [abs_zero]; exact (abs_nonneg _).trans (hC w)
  · apply Eventually.of_forall
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (delay w i)] with n hn
    rw [a.info_sum,if_pos hn]

end Policy

end Retry

end
end FirstBatch.V
