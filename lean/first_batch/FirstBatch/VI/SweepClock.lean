import FirstBatch.VI.SweepCompile
import FirstBatch.VI.SweepFinite
import FirstBatch.VI.Timer

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {n i J L z : ℕ} {x : Tape n} {c : Code} {h : 0 < L} {r : R}

/-- The timer cannot be decremented, nor used as input-address storage. -/
def Private (z : ℕ) : Code → Prop
  | .skip | .inc _ => True
  | .dec i | .query i => z ≠ i
  | .seq a b | .pick a b | .cond _ a b => Private z a ∧ Private z b
  | .loop _ a => Private z a

theorem private_timed (hz : width c < z) : Private z (timed z c) := by
  induction c with
  | skip | inc => trivial
  | query | dec => exact Ne.symm hz.ne
  | seq a b ih jh | pick a b ih jh =>
    exact ⟨ih (max_lt_iff.mp hz).1,jh (max_lt_iff.mp hz).2⟩
  | cond i a b ih jh =>
    have w := max_lt_iff.mp (max_lt_iff.mp hz).2
    exact ⟨ih w.1,jh w.2⟩
  | loop i a ih => exact ⟨trivial,ih (max_lt_iff.mp hz).2⟩

theorem timed_width (hz : width c < z) : width (timed z c) ≤ z := by
  induction c with
  | skip | inc | dec | query => exact hz.le
  | seq a b ih jh | pick a b ih jh =>
    exact max_le (ih (max_lt_iff.mp hz).1) (jh (max_lt_iff.mp hz).2)
  | cond i a b ih jh =>
    have w := max_lt_iff.mp (max_lt_iff.mp hz).2
    exact max_le (max_lt_iff.mp hz).1.le (max_le (ih w.1) (jh w.2))
  | loop i a ih =>
    exact max_le (max_lt_iff.mp hz).1.le (max_le le_rfl (ih (max_lt_iff.mp hz).2))

theorem clock_mono {k s t} (v : Exec k x c r s t) (h : Private z c) : r z ≤ s z := by
  induction v with
  | skip | stop => exact le_rfl
  | inc _ i =>
    by_cases e : z = i
    · subst z; rw [Function.update_self]; omega
    · rw [Function.update_of_ne e]
  | dec _ i | query _ i => rw [Function.update_of_ne (show z ≠ i from h)]
  | seq _ _ ih jh => exact (ih h.1).trans (jh h.2)
  | zero _ _ ih | left _ ih => exact ih h.1
  | pos _ _ ih | right _ ih => exact ih h.2
  | step _ _ _ ih jh => exact (ih h).trans (jh h)

theorem clock_progress {k s t} (hz : width c < z)
    (v : Exec k x (.seq (.inc z) (timed z c)) r s t) : r z < s z := by
  cases v with
  | seq a b =>
    cases a
    have e := clock_mono b (private_timed hz)
    rw [Function.update_self] at e
    exact e

theorem inc_safe (hi : i ≤ J) (h : 0 < L) (x : Tape n) (r : R) :
    Safe x (increment J i) (base J h r) := by
  apply Safe.after (run_work hi h x r 0 false .add (by simp)) rfl
  apply Safe.branch
  split
  · exact .fail _
  · exact .act ..

theorem branch_safe (hi : i ≤ J) (fit : Fits L r) {a b : Cmd (Aux J)}
    (sa : Safe x a (base J h r)) (sb : Safe x b (base J h r)) :
    Safe x (branch J i a b) (base J h r) := by
  apply Safe.after (test_run hi h x 0 false (fit i)) rfl
  apply Safe.branch
  by_cases e : r i = 0
  · simp only [flag,home,e,decide_true,if_true]
    exact Safe.after (reset x _ _) rfl sa
  · simp only [flag,home,e,decide_false,Bool.false_eq_true,if_false]
    exact sb

#print axioms clock_progress
#print axioms branch_safe
end FirstBatch.VI.Sweep
