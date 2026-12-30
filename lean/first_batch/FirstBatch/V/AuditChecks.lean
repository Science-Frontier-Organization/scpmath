import FirstBatch.V.AuditVariance

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

open Lottery

theorem conditions {s : Scenario} (h : s ∈ samples ++ correlated) :
    s.p.Valid ∧ 2*s.p.h ≤ s.m ∧ s.m ≤ 33 := by
  have g : s.enough := of_decide_eq_true (List.all_eq_true.mp sample_counts.2.2.2.1 s h)
  exact ⟨⟨g.1,g.2.1⟩,g.2.2⟩

abbrev W (s : Scenario) := stopped s.p.X (Z s.y) s.m
abbrev observations (s : Scenario) (v : s.p.Valid) := iid (s.p.law v)
def product (s : Scenario) (v : s.p.Valid) :=
  variance (Z s.y) (s.p.law v) * (∫ x, s.p.X x ∂s.p.law v)

def ratio (s : Scenario) (v : s.p.Valid) :=
  s.m * variance (W s) (observations s v) / product s v

/-- Appendix B.3 and B.6 including the boundary M=2h on which the
variance identity holds without the two-sided estimate. -/
theorem exact_mean_variance {s : Scenario} (h : s ∈ samples ++ correlated) :
    let v := (conditions h).1
    (∫ w, W s w ∂observations s v) = (∫ x, Z s.y x ∂s.p.law v) ∧
    variance (W s) (observations s v) =
      (∫ w, (Z s.y (w 0)-Z s.y (w 1))^2/(2*done s.p.X s.m w) ∂observations s v) ∧
    variance (W s) (observations s v) = (s.p.numerator s.y s.m:ℝ)/(64*scale s.m) := by
  obtain ⟨v,hh,hm⟩ := conditions h
  have a : 2*(s.p.h:ℝ) ≤ s.m := by exact_mod_cast hh
  have b := Nat.cast_nonneg (α:=ℝ) s.p.h
  have mz := (bound_fin (Z s.y)).meas
  have t := s.p.lpZ v s.y
  refine ⟨(unbiased _ (s.p.cost v) (Nat.cast_nonneg _) (by linarith) mz
    (t.integrable one_le_two)).2,?_,s.p.variance_exact v s.y hm hh⟩
  rw [W,observations,stopped_var _ (s.p.cost v) (Nat.cast_nonneg _) a mz t]
  simp only [diff,div_mul_eq_div_div]

theorem bounds {s : Scenario} (h : s ∈ compared ++ correlated) :
    ∃ v : s.p.Valid,
      product s v / (s.m+2*(s.p.h:ℝ)) ≤ variance (W s) (observations s v) ∧
      variance (W s) (observations s v) ≤ product s v / (s.m-3*(s.p.h:ℝ)) := by
  have q : s ∈ samples ++ correlated ∧ 3*s.p.h < s.m := by
    rcases List.mem_append.mp h with k|k
    · obtain ⟨a,b⟩ := List.mem_filter.mp k
      exact ⟨List.mem_append.mpr (Or.inl a),of_decide_eq_true b⟩
    · exact ⟨List.mem_append.mpr (Or.inr k),
        (of_decide_eq_true (List.all_eq_true.mp sample_counts.2.2.2.2 s k)).1⟩
  let v := (conditions q.1).1
  have a : 3*(s.p.h:ℝ) < s.m := by exact_mod_cast q.2
  exact ⟨v,(lemma51 _ (s.p.cost v) a (bound_fin _).meas (s.p.lpZ v s.y)).2.2⟩

theorem perfect_correlation {s : Scenario} (h : s ∈ correlated) :
    let v := (conditions (List.mem_append.mpr (Or.inr h))).1
    (∫ w, W s w ∂observations s v) = 1/2 ∧
    ∀ f : ℝ → ℝ → ℝ, (∫ i, f (s.p.X i) (Z s.y i) ∂s.p.law v) =
      (f 1 0 + f s.p.h 1)/2 := by
  have q := of_decide_eq_true (List.all_eq_true.mp sample_counts.2.2.2.2 s h)
  have a : s.p.a = 4 := q.2.1
  have b : s.p.b = 4 := q.2.2.1
  have c : s.p.c = 0 := by simp [Lottery.c,a,b]
  have y : s.y = 1 := q.2.2.2
  have z : s ∈ samples ++ correlated := List.mem_append.mpr (Or.inr h)
  let v := (conditions z).1
  constructor
  · rw [(exact_mean_variance z).1,s.p.mean_reading v]
    norm_num [meanNumerator,y,b,c]
  · intro f
    rw [s.p.average v,a,b,c,y]
    norm_num [X,price,Z]
    ring

deriving instance DecidableEq for Lottery
deriving instance DecidableEq for Scenario

set_option maxRecDepth 16000 in
theorem example_indices : smallest ∈ compared ∧ largest ∈ compared ∧ pairExample ∈ correlated := by
  decide +kernel

theorem example7 :
    let v := (conditions (List.mem_append.mpr (Or.inr example_indices.2.2))).1
    (∫ w, W pairExample w ∂observations pairExample v) = 1/2 ∧
    variance (W pairExample) (observations pairExample v) = 107/1920 := by
  refine ⟨(perfect_correlation example_indices.2.2).1,?_⟩
  have a : pairExample ∈ samples ++ correlated := List.mem_append.mpr (Or.inr example_indices.2.2)
  rw [(exact_mean_variance a).2.2]
  have h : 0 < (scale pairExample.m:ℝ) := by exact_mod_cast scale_pos _
  rw [div_eq_div_iff (by positivity) (by norm_num),mul_comm _ (1920:ℝ)]
  exact_mod_cast extreme_ratios.2.2

#print axioms exact_mean_variance
#print axioms bounds
#print axioms example7

end Audit

end
end FirstBatch.V
