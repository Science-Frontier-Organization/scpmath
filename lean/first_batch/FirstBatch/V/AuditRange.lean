import FirstBatch.V.AuditChecks

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

def low := (21155366961025619395822165 : ℝ)/22416794110717338669023232
def high := (342394789893776129945663135 : ℝ)/281811125963303686124863488

def ratios : Set ℝ := {u | ∃ s ∈ compared, ∃ v : s.p.Valid, u = ratio s v}

variable {s : Scenario}
theorem in_samples (h : s ∈ compared) : s ∈ samples ++ correlated :=
  List.mem_append.mpr (Or.inl (List.mem_filter.mp h).1)

theorem den_pos (h : s ∈ compared) : 0 < (s.den:ℝ) := by
  have q : s.fits := of_decide_eq_true (List.all_eq_true.mp ratio_check s h)
  exact_mod_cast q.1

theorem ratio_eq (h : s ∈ compared) (v : s.p.Valid) :
    ratio s v = (s.num:ℝ)/s.den := by
  have q := conditions (in_samples h)
  exact s.p.ratio_exact v s.y q.2.2 q.2.1

theorem ratio_bounds (h : s ∈ compared) (v : s.p.Valid) :
    low ≤ ratio s v ∧ ratio s v ≤ high := by
  have q : s.fits := of_decide_eq_true (List.all_eq_true.mp ratio_check s h)
  rw [ratio_eq h v,low,high,
    div_le_div_iff₀ (by norm_num) (den_pos h),
    div_le_div_iff₀ (den_pos h) (by norm_num),mul_comm (s.num:ℝ),mul_comm (s.num:ℝ)]
  exact_mod_cast q.2

theorem least_ratio : IsLeast ratios low := by
  have h := example_indices.1
  constructor
  · refine ⟨smallest,h,(conditions (in_samples h)).1,?_⟩
    rw [ratio_eq h,low,div_eq_div_iff (by norm_num) (den_pos h).ne',
      mul_comm (smallest.num:ℝ)]
    exact_mod_cast extreme_ratios.1.symm
  · rintro _ ⟨s,h,v,rfl⟩
    exact (ratio_bounds h v).1

theorem greatest_ratio : IsGreatest ratios high := by
  have h := example_indices.2.1
  constructor
  · refine ⟨largest,h,(conditions (in_samples h)).1,?_⟩
    rw [ratio_eq h,high,div_eq_div_iff (by norm_num) (den_pos h).ne',
      mul_comm (largest.num:ℝ)]
    exact_mod_cast extreme_ratios.2.1.symm
  · rintro _ ⟨s,h,v,rfl⟩
    exact (ratio_bounds h v).2

/-- The two extremal ratios in B.4, to eight decimal places. -/
theorem reported_range :
    IsLeast ratios low ∧ IsGreatest ratios high ∧
    |low - 0.94372848| < 1/200000000 ∧ |high - 1.21497967| < 1/200000000 ∧
    |(107:ℝ)/1920 - 0.05572917| < 1/200000000 := by
  refine ⟨least_ratio,greatest_ratio,?_⟩
  norm_num [low,high,abs_lt]

#print axioms reported_range

end Audit

end
end FirstBatch.V
