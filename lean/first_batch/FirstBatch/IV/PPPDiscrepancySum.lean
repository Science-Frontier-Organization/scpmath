import FirstBatch.IV.PPPDiscrepancyMoment
import Mathlib.MeasureTheory.Integral.Prod

/-! # The independent-sum assertion of Appendix A.1 -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℕ} {u v : ℝ≥0} {k : ℕ}

theorem poisson_add (mU : Measurable U) (mV : Measurable V)
    (hU : P.map U = poissonMeasure u) (hV : P.map V = poissonMeasure v)
    (hUV : IndepFun U V P) :
    P.map (fun ω => U ω + V ω) = poissonMeasure (u+v) := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map mU.aemeasurable mV.aemeasurable).mp hUV
  rw [hU,hV] at h
  have hm := mU.add mV
  letI := isProbabilityMeasure_map hm.aemeasurable (μ := P)
  apply poisson_of_pgf
  intro z hz
  have m := (measurable_of_countable (fun n : ℕ => z^n))
  have mm := (measurable_of_countable (fun r : ℕ × ℕ => z^r.1 * z^r.2))
  rw [integral_map hm.aemeasurable m.aestronglyMeasurable]
  simp_rw [pow_add]
  rw [← integral_map (mU.prodMk mV).aemeasurable mm.aestronglyMeasurable,h,
    integral_prod_mul,poisson_pgf u hz,poisson_pgf v hz,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem poisson_sum {X : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (mX : ∀ i, Measurable (X i)) (hX : ∀ i, P.map (X i) = poissonMeasure (r i))
    (hind : iIndepFun X P) (s : Finset ι) :
    P.map (fun ω => ∑ i ∈ s, X i ω) = poissonMeasure (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have m : Measurable (fun _ : Ω => (0:ℕ)) := measurable_const
    letI := isProbabilityMeasure_map m.aemeasurable (μ := P)
    apply poisson_of_pgf
    intro z hz
    rw [integral_map m.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    have h : IndepFun (fun ω => ∑ j ∈ s, X j ω) (X i) P := by
      simpa only [← Finset.sum_apply] using hind.indepFun_finset_sum_of_not_mem mX hi
    exact poisson_add (mX i) (Finset.measurable_sum _ fun j _ => mX j) (hX i) ih h.symm

theorem poisson_sum_moment {X : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (mX : ∀ i, Measurable (X i)) (hX : ∀ i, P.map (X i) = poissonMeasure (r i))
    (hind : iIndepFun X P) (s : Finset ι) (hk : 0 < k) :
    Integrable (fun ω => (∑ i ∈ s, (X i ω:ℝ))^k) P ∧
    (∫ ω, (∑ i ∈ s, (X i ω:ℝ))^k ∂P) ≤
      appendixConst k * ((∑ i ∈ s, (r i:ℝ)) + (∑ i ∈ s, (r i:ℝ))^k) := by
  have h := poisson_sum mX hX hind s
  obtain ⟨hi,he⟩ := appendixA1 (∑ i ∈ s, r i) hk
  simpa only [Nat.cast_sum,NNReal.coe_sum] using
    pullback_bound (Finset.measurable_sum _ fun i _ => mX i) h hi he

end
end FirstBatch.IV.Poisson.PPP
