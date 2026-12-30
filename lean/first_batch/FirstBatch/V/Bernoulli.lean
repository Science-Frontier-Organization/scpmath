import FirstBatch.V.Test
import FirstBatch.V.Patience

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

def plus (a : ℝ) := (1:ℝ)/2+a
def minus (a : ℝ) := (1:ℝ)/2-a
def odds (a : ℝ) := log (plus a / minus a)
def bernKL (a : ℝ) := plus a * odds a + minus a * log (minus a / plus a)

variable {a : ℝ}
theorem bern_bounds (h : |a| ≤ 1/4) :
    0 < plus a ∧ plus a ≤ 1 ∧ 0 < minus a ∧ minus a ≤ 1 := by
  rw [abs_le] at h
  unfold plus minus
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem reverse_odds (a : ℝ) : log (minus a / plus a) = -odds a := by
  rw [odds,←log_inv,inv_div]

theorem kl_eq (a : ℝ) : bernKL a = 2*a * odds a := by
  rw [bernKL,reverse_odds]
  unfold plus minus
  ring

theorem odds_neg (a : ℝ) : odds (-a) = -odds a := by
  rw [←reverse_odds,odds,plus,minus,minus,plus]
  ring_nf

theorem odds_pos_bound (ha : 0 ≤ a) (hi : a ≤ 1/4) :
    0 ≤ odds a ∧ odds a ≤ 8*a := by
  have p := bern_bounds (show |a| ≤ 1/4 by rwa [abs_of_nonneg ha])
  constructor
  · exact log_nonneg ((one_le_div p.2.2.1).mpr (by unfold plus minus; linarith))
  · apply (log_le_sub_one_of_pos (div_pos p.1 p.2.2.1)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ p.2.2.1]
    unfold plus minus
    nlinarith

/-- The full two-sided perturbation range in Lemma 3.1. -/
theorem lemma31 (h : |a| ≤ 1/4) :
    bernKL a = 2*a*log ((1+2*a)/(1-2*a)) ∧ 0 ≤ bernKL a ∧ bernKL a ≤ 16*a^2 := by
  have q : odds a = log ((1+2*a)/(1-2*a)) := by
    unfold odds plus minus
    congr 1
    rw [show 1+2*a = 2*(1/2+a) by ring,show 1-2*a = 2*(1/2-a) by ring]
    exact (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm
  have v := odds_pos_bound (abs_nonneg a) h
  have e : bernKL a = 2 * |a| * odds |a| := by
    rw [kl_eq]
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha,odds_neg]
      ring
  refine ⟨by rw [kl_eq,q],?_,?_⟩
  · rw [e]
    exact mul_nonneg (by positivity) v.1
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left v.2 (abs_nonneg a),sq_abs a]

def toss (p : ℝ) (u : I) : I := if (u:ℝ) ≤ p then 1 else 0

theorem uniform_split (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : I → ℝ) :
    ∫ u : I, f (toss p u) = p * f 1 + (1-p)*f 0 := by
  let s := {u : I | (u:ℝ) ≤ p}
  have ms : MeasurableSet s := measurableSet_le measurable_subtype_coe measurable_const
  have e : (fun u => f (toss p u)) =
      fun u => s.indicator (fun _ => f 1) u + sᶜ.indicator (fun _ => f 0) u := by
    funext u
    by_cases h : (u:ℝ) ≤ p <;> simp [toss,s,h,Set.indicator]
  rw [e,integral_add ((integrable_const _).indicator ms) ((integrable_const _).indicator ms.compl),
    integral_indicator_const _ ms,integral_indicator_const _ ms.compl,measureReal_compl ms,
    show (volume : Measure I).real s = p from coin p hp hp']
  simp

theorem tilt_bernoulli (h : |a| ≤ 1/4) (u v : ℝ) :
    plus a * (exp (-odds a)*u) + minus a * (exp (odds a)*v) = plus a*v + minus a*u := by
  have p := bern_bounds h
  have hp := p.1
  have hm := p.2.2.1
  rw [exp_neg,odds,exp_log (by positivity),inv_div]
  field_simp
  ring

#print axioms lemma31

end
end FirstBatch.V
