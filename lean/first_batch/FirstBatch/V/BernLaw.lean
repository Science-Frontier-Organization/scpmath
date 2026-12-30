import FirstBatch.V.Bernoulli
import FirstBatch.V.Tilt

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

/-- The common state x can include a waiting time, an independent seed,
or a retry parameter. Its law is left arbitrary. -/
structure Profile (α : Type*) [MeasurableSpace α] where
  bias : α → ℝ
  meas : Measurable bias
  small : ∀ x, |bias x| ≤ 1/4

namespace Profile
variable (p : Profile α)

def neg : Profile α where
  bias x := -p.bias x
  meas := p.meas.neg
  small x := by rw [abs_neg]; exact p.small x

def draw (x : α × I) := (x.1,toss (plus (p.bias x.1)) x.2)
def turn (x : α × I) := (x.1,unitInterval.symm x.2)
def likelihood (x : α × I) :=
  if x.2 = 1 then odds (p.bias x.1) else -odds (p.bias x.1)
def information (x : α × I) := bernKL (p.bias x.1)

theorem meas_draw : Measurable p.draw := by
  have m : MeasurableSet {x : α × I | (x.2:ℝ) ≤ plus (p.bias x.1)} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_snd)
      (measurable_const.add (p.meas.comp measurable_fst))
  exact measurable_fst.prodMk (Measurable.ite m measurable_const measurable_const)

theorem meas_turn : Measurable (turn (α:=α)) :=
  measurable_fst.prodMk (unitInterval.measurable_symm.comp measurable_snd)

theorem meas_odds : Measurable (fun x => odds (p.bias x)) :=
  ((measurable_const.add p.meas).div (measurable_const.sub p.meas)).log

theorem test_likelihood : Test p.likelihood := by
  have m := p.meas_odds.comp (measurable_fst : Measurable (Prod.fst : α × I → α))
  refine ⟨Measurable.ite (measurable_snd (measurableSet_singleton 1)) m m.neg,2,fun x => ?_⟩
  have a := odds_pos_bound (abs_nonneg _) (p.small x.1)
  have b : |odds (p.bias x.1)| ≤ 2 := by
    have h : odds |p.bias x.1| ≤ 2 := by linarith [p.small x.1]
    rcases le_total 0 (p.bias x.1) with q|q
    · rw [abs_of_nonneg q] at a h
      rw [abs_of_nonneg a.1]
      exact h
    · rw [abs_of_nonpos q,odds_neg] at a h
      rwa [abs_of_nonpos (by linarith : odds (p.bias x.1) ≤ 0)]
  unfold likelihood
  split_ifs <;> simpa

theorem test_information : Test p.information := by
  have e : p.information = fun x => 2 * p.bias x.1 * odds (p.bias x.1) :=
    funext fun _ => kl_eq _
  refine ⟨?_,1,fun x => ?_⟩
  · rw [e]
    exact (measurable_const.mul (p.meas.comp measurable_fst)).mul
      (p.meas_odds.comp measurable_fst)
  · have a := lemma31 (p.small x.1)
    unfold information
    rw [abs_of_nonneg a.2.1]
    nlinarith [sq_abs (p.bias x.1),abs_nonneg (p.bias x.1),p.small x.1]

def law (ν : Measure α) : Measure (α × I) := (ν.prod volume).map p.draw

variable (ν : Measure α) [IsProbabilityMeasure ν]

instance law_prob : IsProbabilityMeasure (p.law ν) :=
  ⟨by rw [law,Measure.map_apply p.meas_draw MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

omit [IsProbabilityMeasure ν] in
theorem draw_law : MeasurePreserving p.draw (ν.prod volume) (p.law ν) := ⟨p.meas_draw,rfl⟩

theorem expect {f : α × I → ℝ} (t : Test f) :
    ∫ x, f x ∂p.law ν = ∫ x, plus (p.bias x)*f (x,1) + minus (p.bias x)*f (x,0) ∂ν := by
  rw [←pull (p.draw_law ν) t.meas,integral_prod _ ((t.comp p.meas_draw).int _)]
  congr 1
  funext x
  have b := bern_bounds (p.small x)
  have e : minus (p.bias x) = 1-plus (p.bias x) := by unfold plus minus; ring
  rw [e]
  exact uniform_split _ b.1.le b.2.1 (fun y => f (x,y))

theorem turn_expect {f : α × I → ℝ} (t : Test f) :
    ∫ x, f (turn x) ∂p.law ν = ∫ x, f x ∂p.neg.law ν := by
  rw [p.expect ν (t.comp meas_turn),p.neg.expect ν t]
  congr 1
  funext x
  simp [turn,neg,plus,minus]
  ring

theorem turn_law : MeasurePreserving turn (p.law ν) (p.neg.law ν) := by
  refine ⟨meas_turn,?_⟩
  ext s hs
  have h := p.turn_expect ν (Test.prob hs)
  rw [←integral_map meas_turn.aemeasurable (Test.prob hs).meas.aestronglyMeasurable,
    integral_indicator_const _ hs,integral_indicator_const _ hs] at h
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa [Measure.real] using h

def tilt : Tilt (p.law ν) where
  τ := turn
  measurable := meas_turn
  involutive x := by simp [turn]
  L := p.likelihood
  K := p.information
  testL := p.test_likelihood
  testK := p.test_information
  change f t := by
    rw [p.expect ν (p.test_likelihood.neg.exponential.mul t),p.expect ν (t.comp meas_turn)]
    congr 1
    funext x
    simpa [likelihood,turn] using tilt_bernoulli (p.small x) (f (x,1)) (f (x,0))
  center f t h := by
    rw [p.expect ν (t.mul p.test_likelihood),p.expect ν (t.mul p.test_information)]
    congr 1
    funext x
    have g : f (x,0) = f (x,1) := by simpa [turn] using h (x,1)
    simp [information,likelihood,kl_eq,g,plus,minus]
    ring
end Profile

end
end FirstBatch.V
