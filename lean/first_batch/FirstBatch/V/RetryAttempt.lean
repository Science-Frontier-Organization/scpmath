import FirstBatch.V.RetryPolicy
import FirstBatch.V.RetryCondition

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

namespace Policy

variable {f : History → ℝ} (a : Policy f) {B : ℝ}

def attempts (i j : ℕ) := {w | j ≤ a.effort w i}
def first (i j : ℕ) := {w | delay w i = j} ∩ a.attempts i j

theorem meas_attempts (i j : ℕ) : MeasurableSet (a.attempts i j) :=
  measurableSet_le measurable_const (a.meas i)
theorem meas_first (i j : ℕ) : MeasurableSet (a.first i j) :=
  ((meas_delay i) (measurableSet_singleton j)).inter (a.meas_attempts i j)

abbrev vary (w : History) (i : ℕ) (x : Latent) (u : I) (n : ℕ) : History :=
  Function.update w i ((x,n),u)

/-- If a j-th attempt is made on a wait of exactly j, it must also be
made if the first j−1 trials are failures and success never comes. -/
theorem no_lookahead (w : History) (i j : ℕ) (x : Latent) (u : I)
    (h : vary w i x u j ∈ a.attempts i j) (n : ℕ) (hn : j ≤ n ∨ n = 0) :
    vary w i x u n ∈ a.attempts i j := by
  let z := vary w i x u n
  let v := vary w i x u j
  have e (k : ℕ) (hk : k ≠ i) : v k = z k := by
    simp [v,z,vary,Function.update_of_ne hk]
  by_contra g
  have r : ¬ j ≤ a.effort z i := g
  have b : a.effort v = a.effort z := by
    refine (a.stable z v ?_ ?_ ?_).1
    · intro k
      by_cases q : k = i
      · subst k; simp [qAt,v,z,vary]
      · unfold qAt; rw [e k q]
    · intro k
      change (v k).2 = (z k).2
      by_cases q : k = i
      · subst k; simp [v,z,vary]
      · rw [e k q]
    · intro k
      change record (reveal (v k).1) _ = record (reveal (z k).1) _
      by_cases q : k = i
      · subst k
        have b : ¬hit n (a.effort z i) := by unfold hit; omega
        have c : ¬hit j (a.effort z i) := fun s => r s.2
        rw [show v i = ((x,j),u) from Function.update_self ..,
          show z i = ((x,n),u) from Function.update_self ..]
        simp [record,reveal,billed,b,c]
      · rw [e k q]
  apply r
  rw [←b]
  exact h

variable (κ : Kernel I ℕ) [IsMarkovKernel κ] (ν : Measure I) [IsProbabilityMeasure ν]
  (p : Profile I)

def info (i j : ℕ) :=
  (a.first i j).indicator (fun w => (signs κ ν p).K (w i))
def debit (c : ℝ) (i j : ℕ) := (a.attempts i j).indicator (fun _ => c)

theorem test_info (i j : ℕ) : Test (a.info κ ν p i j) :=
  ((signs κ ν p).testK.comp (measurable_pi_apply i)).on_set (a.meas_first i j)
theorem test_debit (c : ℝ) (i j : ℕ) : Test (a.debit c i j) :=
  (Test.const _).on_set (a.meas_attempts i j)

/-- Integrate the hazard over the other units, seed and fixed latent
(q,Y). At the first success a single new observation is revealed. -/
theorem per_attempt (g : Geometric κ) {c : ℝ} (hc : 0 ≤ c)
    (hk : ∀ x : Latent, (x.1:ℝ) * p.information x ≤ c) (i : ℕ) {j : ℕ} (hj : 0 < j) :
    ∫ w, a.info κ ν p i j w ∂experiment κ (p.law ν) ≤
    ∫ w, a.debit c i j w ∂experiment κ (p.law ν) := by
  apply one_le κ ν p i (a.test_info κ ν p i j) (a.test_debit c i j)
  intro w x u
  let A := {n | vary w i x u n ∈ a.attempts i j}
  have e : (fun n => a.info κ ν p i j (vary w i x u n)) =
      ({j} ∩ A : Set ℕ).indicator (fun _ => p.information x) := by
    funext n
    have v : vary w i x u n i = ((x,n),u) := Function.update_self ..
    have h : vary w i x u n ∈ a.first i j ↔ n ∈ ({j} ∩ A : Set ℕ) := by
      simp only [first,Set.mem_inter_iff,Set.mem_setOf_eq,delay,v,Set.mem_singleton_iff,A]
    unfold info
    by_cases b : vary w i x u n ∈ a.first i j
    · rw [Set.indicator_of_mem b,Set.indicator_of_mem (h.mp b),v]
      rfl
    · rw [Set.indicator_of_not_mem b,Set.indicator_of_not_mem (mt h.mpr b)]
  change (∫ n, a.info κ ν p i j (vary w i x u n) ∂κ x.1) ≤ _
  rw [e]
  exact hazard κ g x.1 hj hc (hk x) A (a.no_lookahead w i j x u)

end Policy

end Retry

end
end FirstBatch.V
