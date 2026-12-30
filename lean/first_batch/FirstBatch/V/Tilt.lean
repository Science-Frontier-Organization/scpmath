import FirstBatch.V.Test

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
/-- A single-case change of law. The public coordinates are fixed by τ.
The density of the alternative law relative to μ is exp(-L).
K is the conditional expected log likelihood given the public information. -/
structure Tilt (μ : Measure α) where
  τ : α → α
  measurable : Measurable τ
  involutive : Function.Involutive τ
  L : α → ℝ
  K : α → ℝ
  testL : Test L
  testK : Test K
  change : ∀ f : α → ℝ, Test f →
    (∫ x, exp (-L x) * f x ∂μ) = ∫ x, f (τ x) ∂μ
  center : ∀ f : α → ℝ, Test f → (∀ x, f (τ x) = f x) →
    (∫ x, f x * L x ∂μ) = ∫ x, f x * K x ∂μ

namespace Tilt
variable {μ : Measure α} (d : Tilt μ)

def one (i : ℕ) (w : ℕ → α) := Function.update w i (d.τ (w i))
def many (s : Finset ℕ) (w : ℕ → α) (i : ℕ) := if i ∈ s then d.τ (w i) else w i
def all := stream d.τ

theorem meas_one (i : ℕ) : Measurable (d.one i) :=
  (refresh_meas i).comp (measurable_id.prodMk (d.measurable.comp (measurable_pi_apply i)))

theorem meas_many (s : Finset ℕ) : Measurable (d.many s) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ s
  · simp only [many,if_pos h]; exact d.measurable.comp (measurable_pi_apply _)
  · simp only [many,if_neg h]; exact measurable_pi_apply _

theorem meas_all : Measurable d.all := stream_meas d.measurable

theorem one_put (i : ℕ) (w : ℕ → α) (x : α) :
    d.one i (Function.update w i x) = Function.update w i (d.τ x) := by
  simp [one]

theorem one_sq (i : ℕ) (w : ℕ → α) : d.one i (d.one i w) = w := by
  simp [one,d.involutive _]

theorem change_one [IsProbabilityMeasure μ] (i : ℕ) {f : (ℕ → α) → ℝ} (t : Test f) :
    (∫ w, exp (-d.L (w i)) * f w ∂iid μ) = ∫ w, f (d.one i w) ∂iid μ := by
  have p := ((d.testL.comp (measurable_pi_apply i)).neg.exponential.mul t)
  have q := t.comp (d.meas_one i)
  rw [resample μ i p.meas (p.int _),resample μ i q.meas (q.int _)]
  congr 1
  funext w
  simp only [Function.update_self,one_put]
  exact d.change _ (t.comp (measurable_update w))

theorem center_one [IsProbabilityMeasure μ] (i : ℕ) {f : (ℕ → α) → ℝ} (t : Test f) (h : ∀ w, f (d.one i w) = f w) :
    (∫ w, f w * d.L (w i) ∂iid μ) = ∫ w, f w * d.K (w i) ∂iid μ := by
  have p := t.mul (d.testL.comp (measurable_pi_apply i))
  have q := t.mul (d.testK.comp (measurable_pi_apply i))
  rw [resample μ i p.meas (p.int _),resample μ i q.meas (q.int _)]
  congr 1
  funext w
  simp only [Function.update_self]
  exact d.center _ (t.comp (measurable_update w)) (fun x => by simpa only [one_put] using h (Function.update w i x))

theorem many_insert {i : ℕ} {s : Finset ℕ} (hi : i ∉ s) (w : ℕ → α) :
    d.one i (d.many s w) = d.many (insert i s) w := by
  funext j
  by_cases h : j=i
  · subst j
    simp [one,many,hi]
  · simp [one,many,h]

theorem many_score {i : ℕ} {s : Finset ℕ} (hi : i ∉ s) (w : ℕ → α) :
    (∑ j ∈ s, d.L (d.one i w j)) = ∑ j ∈ s, d.L (w j) := by
  apply sum_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl; exact hi hj
  simp [one,h]

theorem change_many [IsProbabilityMeasure μ] (s : Finset ℕ) {f : (ℕ → α) → ℝ} (t : Test f) :
    (∫ w, exp (-(∑ i ∈ s, d.L (w i))) * f w ∂iid μ) =
      ∫ w, f (d.many s w) ∂iid μ := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [show d.many ∅ = id by funext w i; simp [many]]
  | @insert i s hi ih =>
    have ts := Test.sum s (fun j => d.testL.comp (measurable_pi_apply j))
    have e (w : ℕ → α) :
        exp (-(∑ j ∈ insert i s, d.L (w j))) * f w =
          exp (-d.L (w i)) * (exp (-(∑ j ∈ s, d.L (w j))) * f w) := by
      rw [sum_insert hi,neg_add,exp_add,mul_assoc]
    simp only [e]
    rw [change_one _ i (ts.neg.exponential.mul t)]
    simp only [many_score d hi]
    simpa only [many_insert d hi] using ih (t.comp (d.meas_one i))

end Tilt

end
end FirstBatch.V
