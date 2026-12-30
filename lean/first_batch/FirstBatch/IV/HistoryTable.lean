import FirstBatch.IV.HistoryDigits

namespace FirstBatch.IV.Checks
open Finset

/-! All five rows of the deterministic recurrence table. -/

def summary (x k d s t u : ℕ) : Prop :=
  sumAt (fun i => if 0 < digit x i then 1 else 0) k = d ∧
  sumAt (fun i => digit x i * i^1) k = s ∧
  sumAt (fun i => digit x i * i^2) k = t ∧
  sumAt (fun i => digit x i * i^3) k = u

def Row (b n t d s u v : ℕ) :=
  Fintype.card (Book b n) = t ∧ distinct b n = d ∧ moment b n 1 = s ∧
  moment b n 2 = u ∧ moment b n 3 = v ∧
  ∀ U : Book b n, Z (extend U) n = output U

theorem row_of_code {b n t d s u v : ℕ} (h : n.factorial^b < 8192)
    (ht : n.factorial^b = t) (hs : summary (packed b n) (topVal b n) d s u v) :
    Row b n t d s u v := by
  unfold summary at hs
  rw [exact_distinct h,exact_moment h,exact_moment h,exact_moment h] at hs
  exact ⟨(numBooks b n).trans ht,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,counts_intervals⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem history_table :
    Row 1 6 720 30 13327 282597 6953959 ∧
    Row 1 7 5040 55 130922 4010638 147675632 ∧
    Row 2 3 36 9 516 8076 137436 ∧
    Row 2 4 576 26 15552 481536 17094912 ∧
    Row 3 3 216 15 6048 188784 6514560 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply row_of_code
  all_goals first | decide +kernel | unfold summary; decide +kernel

#print axioms history_table
end FirstBatch.IV.Checks
