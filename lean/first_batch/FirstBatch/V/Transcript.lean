import FirstBatch.V.KLLimit
import FirstBatch.V.Adaptive

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real Topology
open scoped Classical

variable {D : Cap} {B : ℝ} {f : Path → ℝ} (F : Measure ℕ) [IsProbabilityMeasure F]
    (b : ℝ)
def squaredBias (b : ℝ) (x : Trial) := (costProfile b).bias x.1.1 ^ 2

theorem bias_test : Test (squaredBias b) := by
  have q : Test (fun x : Trial => (costProfile b).bias x.1.1) :=
    ⟨(costProfile b).meas.comp measurable_fst.fst,1/4,fun x => (costProfile b).small _⟩
  unfold squaredBias
  simp only [pow_two]
  exact q.mul q

theorem signals_nonneg (x : Trial) : 0 ≤ (signals F b).K x :=
  (lemma31 ((costProfile b).small x.1.1)).2.1

namespace Purchase
variable (p : Purchase D f)

/-- (3.6) in the terminal transcript with the exact random set of all
distinct reveals. The same result at any finite truncation is (A.1). -/
theorem eq36 (h : p.Expected (positive F b) B) :
    (p.selected F b).relEntropy ≤ 16 * (∫ w, (p.selected F b).tally (squaredBias b) w
      ∂dataLaw (positive F b)) := by
  let s := p.selected F b
  have h' := p.stops F b h
  have a := (s.tally_convergence h' (signals F b).testK).1
  have c := (s.tally_convergence h' (bias_test b)).1
  rw [s.exact_chain h' (signals_nonneg F b),←integral_const_mul]
  apply integral_mono a (c.const_mul _)
  intro w
  dsimp only [Selection.tally]
  split_ifs
  · rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => (lemma31 ((costProfile b).small (w i).1.1)).2.2
  · simp
end Purchase

namespace Adaptive
variable (p : Adaptive D B f)

/-- The empty readout here retains the full acquired set. The entropy
is tested against *all* functions measurable from that set and the
public costs, not just a chosen estimator. -/
def prefixAt (m : ℕ) : Allocation D m (fun _ => 0) where
  effort := p.clock m
  meas := p.meas m
  output := measurable_const
  cap := p.cap m
  budget w s := by exact_mod_cast p.elapsed w m s
  stable _ _ e h := ⟨p.stable_until e h m le_rfl,rfl⟩

abbrev transcript (m : ℕ) :=
  (p.prefixAt (min m ⌊B⌋₊)).oracle.selected F b

theorem eqA1 (m : ℕ) :
    (p.transcript F b m).relEntropy ≤ 16 * (∫ w, (p.transcript F b m).tally
      (squaredBias b) w ∂dataLaw (positive F b)) :=
  let a := p.prefixAt (min m ⌊B⌋₊)
  a.oracle.eq36 F b (a.oracle.expected_of_bound a.bounded _)

theorem paid_limit (hb : 0 ≤ B) :
    Tendsto (fun m => (p.transcript F b m).relEntropy) atTop
      (𝓝 ((p.allocation hb).oracle.selected F b).relEntropy) := by
  let a := p.allocation hb
  let s := a.oracle.selected F b
  have h := a.oracle.stops F b (a.oracle.expected_of_bound a.bounded _)
  apply s.entropy_limit h (signals_nonneg F b)
  · intro n
    apply Eventually.of_forall
    intro w i hi
    have g : hit (time w i) (p.clock (min n ⌊B⌋₊) w i) := hi
    exact ⟨g.1,g.2.trans (p.mono w i (min_le_right ..))⟩
  · apply Eventually.of_forall
    intro w i hi
    filter_upwards [eventually_ge_atTop ⌊B⌋₊] with n hn
    unfold transcript
    rw [min_eq_right hn]
    exact hi

end Adaptive
#print axioms Purchase.eq36
#print axioms Adaptive.eqA1
#print axioms Adaptive.paid_limit

end
end FirstBatch.V
