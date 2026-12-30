import FirstBatch.V.Observable

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Online

variable {D : Cap} {B : ℝ} {f : Path → ℝ} (p : Adaptive D B f)

/-- Execute an abstract policy with real paid counters. Internally
simulated waiting after a reveal is free and makes no new observation. -/
def compile : Rule where
  next t v := paid v (p.clock (t+1) v)
  result := f
  meas_next t := paid_meas measurable_id (measurable_pi_lambda _ (p.meas (t+1)))
  meas_result := p.measurable

lemma advance_one {k l : ℕ} (h : k ≤ l) (e : l ≤ k+1) (x : Case) :
    billed (entry x k).1 l = billed x.1 l := by
  by_cases a : hit x.1 k
  · rw [entry,if_pos a]
  rw [entry,if_neg a]
  change billed 0 l = _
  unfold hit at a
  unfold billed hit
  split_ifs <;> omega

lemma unit_le (w : Path) (t i : ℕ) : p.clock (t+1) w i ≤ p.clock t w i + 1 := by
  have h := p.step t w (i+1)
  rw [sum_range_succ,sum_range_succ] at h
  have g : (∑ j ∈ range i, p.clock t w j) ≤ ∑ j ∈ range i, p.clock (t+1) w j :=
    sum_le_sum fun j _ => p.mono w j (Nat.le_succ _)
  omega

theorem run_eq (w : Path) (t : ℕ) :
    (compile p).run w t = paid w (p.clock t w) := by
  induction t with
  | zero => funext i; simp [paid,Rule.run,p.initial,billed_zero]
  | succ t ih =>
    obtain ⟨s,m⟩ := view_records w (p.clock t w)
    have e := p.causal _ _ _ s (p.stable_until s m t le_rfl) m
    rw [Rule.run,ih,view_paid]
    change paid _ (p.clock _ _) = _
    rw [e]
    funext i
    exact advance_one (p.mono w i (Nat.le_succ _)) (unit_le p w t i) (w i).1

theorem read_eq (w : Path) (t : ℕ) :
    (compile p).read t w = view w (p.clock t w) := by
  rw [Rule.read,run_eq,view_paid]

theorem readout : (compile p).report B = f := by
  funext w
  rw [Rule.report,read_eq]
  obtain ⟨s,m⟩ := view_records w (p.clock ⌊B⌋₊ w)
  exact p.result _ _ s (p.stable_until s m _ le_rfl) m

lemma bill_mono (a : ℕ) : Monotone (billed a) := by
  intro x y h
  unfold billed hit
  split_ifs <;> omega

lemma bill_inc (a : ℕ) {i j : ℕ} (h : i ≤ j) :
    billed a j + i ≤ billed a i + j := by
  unfold billed hit
  split_ifs <;> omega

theorem legal : (compile p).Legal D where
  mono w i t u h := by
    simp only [run_eq,paid]
    exact bill_mono _ (p.mono w i h)
  unit w t n := by
    simp only [run_eq,paid]
    have e := sum_le_sum (s := range n) fun i _ =>
      bill_inc (time w i) (p.mono w i (Nat.le_succ t))
    simp only [sum_add_distrib,Nat.succ_eq_add_one] at e
    have a := p.step t w n
    omega
  cap w t i := by
    rw [run_eq]
    exact inCap_smaller (p.cap t w i) (billed_le ..)
  stop w t := by
    funext i
    simp only [run_eq,paid,rebill]

/-- The class in (2.1) and (2.2) expressed using measurable decisions
on past records, with no debit after the first completion of a case. -/
theorem policy_iff :
    f ∈ adaptive D B ↔ ∃ r : Rule, r.Legal D ∧ r.report B = f := by
  constructor
  · rintro ⟨q⟩
    exact ⟨compile q,legal q,readout q⟩
  · rintro ⟨r,h,rfl⟩
    exact ⟨r.adaptiveRule B h⟩

#print axioms policy_iff
#print axioms run_eq
end Online

end
end FirstBatch.V
