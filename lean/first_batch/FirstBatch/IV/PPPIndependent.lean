import FirstBatch.IV.PPPJoint
import FirstBatch.IV.WienerChar

/-! # Independence of counts, by characteristic functions

This proof reuses the finite-dimensional Fourier uniqueness lemma from
the Gaussian construction. It establishes joint independence, including
partitions whose individual count distributions are degenerate. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset Wiener
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

lemma wave_nat_mul (k : ℕ) (t : ℝ) : wave (k*t) = wave t ^ k := by
  rw [wave,wave,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.exp_nat_mul,mul_assoc]

lemma independent_of_pgf {X : ι → Ω → ℕ} (mX : ∀ i, Measurable (X i))
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      (∫ ω, ∏ i, z i ^ X i ω ∂P) = ∏ i, ∫ ω, z i ^ X i ω ∂P) :
    iIndepFun X P := by
  let Y : ι → Ω → ℝ := fun i ω => X i ω
  have mY (i) : Measurable (Y i) := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (mX i)
  have hy : iIndepFun Y P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (mY i).aemeasurable)]
    haveI (i : ι) : IsProbabilityMeasure (P.map (Y i)) := isProbabilityMeasure_map (mY i).aemeasurable
    apply vector_ext
    intro w
    rw [integral_map (measurable_pi_lambda _ mY).aemeasurable
      (by apply Continuous.aestronglyMeasurable; fun_prop)]
    simp_rw [wave_sum]
    rw [integral_pi_prod (fun i => P.map (Y i)) (fun i y => wave (y * w i))]
    have he (i) : (∫ y, wave (y * w i) ∂P.map (Y i)) =
        ∫ ω, wave (Y i ω * w i) ∂P := by
      rw [integral_map (mY i).aemeasurable (by apply Continuous.aestronglyMeasurable; fun_prop)]
    simp_rw [he,Y,wave_nat_mul]
    exact h (fun i => wave (w i)) (fun i => (wave_norm _).le)
  have mf : Measurable (fun x : ℝ => ⌊x⌋₊) := Nat.floor_mono.measurable
  have hi := hy.comp (fun _ x => ⌊x⌋₊) (fun _ => mf)
  simpa only [Function.comp_def,Y,Nat.floor_natCast] using hi

variable (S : Source) {N : ℕ} {D : ι → Set Plane}

theorem counts_independent (mD : ∀ i, MeasurableSet (D i))
    (hD : ∀ i, D i ⊆ triangle N) (hd : Pairwise (fun i j => Disjoint (D i) (D j))) :
    iIndepFun (fun i ω => countIn (D i) (cloud N ω)) (sampleLaw S) := by
  apply independent_of_pgf (fun i => count_measurable (mD i) N)
  intro z hz
  rw [joint_pgf S mD hD hd hz]
  exact Finset.prod_congr rfl fun i _ => (count_pgf S (mD i) (hD i) (hz i)).symm

theorem counts_law (mD : ∀ i, MeasurableSet (D i))
    (hD : ∀ i, D i ⊆ triangle N) (hd : Pairwise (fun i j => Disjoint (D i) (D j))) :
    (sampleLaw S).map (fun ω i => countIn (D i) (cloud N ω)) =
      Measure.pi (fun i => poissonMeasure (S.μ (D i)).toNNReal) := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (count_measurable (mD i) N).aemeasurable)).mp (counts_independent S mD hD hd)
  exact h.trans (congrArg Measure.pi (funext fun i => count_law S (mD i) (hD i)))

end
end FirstBatch.IV.Poisson.PPP
