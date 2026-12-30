import FirstBatch.IV.PPPMark

/-! # Splitting and superposition for a finite set of marked rows -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory PPP Finset
open scoped Classical NNReal ENNReal
noncomputable section

variable {ι κ : Type*}

def Batch.mass (b : Batch) (D : Set Plane) := (b.size:ℝ) * b.locations.real D
def amount (d : ι → Batch) (s : Finset ι) (D : Set Plane) := ∑ i ∈ s, (d i).mass D

variable (d : ι → Batch) (s : Finset ι)

lemma Batch.mass_nonneg (b : Batch) (D : Set Plane) : 0 ≤ b.mass D :=
  mul_nonneg b.size.coe_nonneg measureReal_nonneg

lemma amount_nonneg (D : Set Plane) : 0 ≤ amount d s D :=
  sum_nonneg fun _ _ => Batch.mass_nonneg _ _

lemma many_tests {f : Plane → ℂ} (mf : Measurable f) (hf : ∀ p, ‖f p‖ ≤ 1) :
    (∫ ω, ∏ i ∈ s, rowTest f (row (ω i)) ∂family d) =
      Complex.exp (∑ i ∈ s, ((d i).size:ℂ) * ((∫ p, f p ∂(d i).locations)-1)) := by
  rw [family,product_mean (fun i => (d i).law) s (fun _ x => rowTest f (row x))
    (fun _ => (measurable_rowTest mf).comp row_measurable),Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (d i).test mf hf

lemma item_pgf {D : Set Plane} (mD : MeasurableSet D) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∫ ω, z ^ items s D ω ∂family d) = Complex.exp ((amount d s D:ℂ)*(z-1)) := by
  have mf : Measurable (fun p => z ^ PPP.hit D p) :=
    (measurable_of_countable (fun n : ℕ => z^n)).comp (measurable_hit mD)
  have he (ω : Family ι) : z ^ items s D ω =
      ∏ i ∈ s, rowTest (fun p => z ^ PPP.hit D p) (row (ω i)) := by
    simp only [items,rowTest,rowTally,Finset.prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [many_tests d s mf (fun p => norm_pow_one hz _),amount,Complex.ofReal_sum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indicator_mean _ mD,add_sub_cancel_left,Batch.mass,Complex.ofReal_mul,← mul_assoc]

theorem items_law {D : Set Plane} (mD : MeasurableSet D) :
    (family d).map (items s D) = poissonMeasure (amount d s D).toNNReal := by
  have m := (items_measurable s mD).aemeasurable (μ := family d)
  letI := isProbabilityMeasure_map m
  apply poisson_of_pgf
  intro z hz
  rw [integral_map m (measurable_of_countable _).aestronglyMeasurable,item_pgf d s mD hz,
    Real.coe_toNNReal _ (amount_nonneg _ _ _)]

variable [Fintype κ] {D : κ → Set Plane}

theorem item_joint_pgf (mD : ∀ j, MeasurableSet (D j))
    (hd : Pairwise (fun j k => Disjoint (D j) (D k)))
    {z : κ → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    (∫ ω, ∏ j, z j ^ items s (D j) ω ∂family d) =
      ∏ j, Complex.exp ((amount d s (D j):ℂ) * (z j - 1)) := by
  have he (ω : Family ι) : (∏ j, z j ^ items s (D j) ω) =
      ∏ i ∈ s, rowTest (tint D z) (row (ω i)) := by
    unfold items rowTest tint
    conv_rhs => enter [2,i]; rw [Finset.prod_comm]
    rw [Finset.prod_comm]
    simp only [rowTally,Finset.prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [many_tests d s (tint_measurable mD z) (tint_norm D hz),← Complex.exp_sum]
  simp_rw [tint_mean _ mD hd z,add_sub_cancel_left,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [amount,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Batch.mass,Complex.ofReal_mul,mul_assoc]

theorem items_indep (mD : ∀ j, MeasurableSet (D j))
    (hd : Pairwise (fun j k => Disjoint (D j) (D k))) :
    iIndepFun (fun j => items s (D j)) (family d) := by
  apply independent_of_pgf (fun j => items_measurable s (mD j))
  intro z hz
  rw [item_joint_pgf d s mD hd hz]
  exact Finset.prod_congr rfl fun i _ => (item_pgf d s (mD i) (hz i)).symm

theorem items_joint_law (mD : ∀ j, MeasurableSet (D j))
    (hd : Pairwise (fun j k => Disjoint (D j) (D k))) :
    (family d).map (fun ω j => items s (D j) ω) =
      Measure.pi (fun j => poissonMeasure (amount d s (D j)).toNNReal) := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j => (items_measurable s (mD j)).aemeasurable)).mp (items_indep d s mD hd)
  exact h.trans (congrArg Measure.pi (funext fun j => items_law d s (mD j)))

end
end FirstBatch.IV.Poisson.Marked
