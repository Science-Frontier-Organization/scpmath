import FirstBatch.IV.AppendixColorMarks

/-! # Appendix C.3. Joint law of every bin in a fair split -/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def rate (r : ι → ℝ≥0) (d : ι → Bool → κ) (j : κ) : ℝ≥0 :=
  ∑ i, ((if j = d i true then r i/2 else 0) + (if j = d i false then r i/2 else 0))

lemma groups (r : ι → ℝ≥0) (d : ι → Bool → κ) (z : κ → ℂ) :
    (∑ i, (r i:ℂ) * (mid d z i-1)) = ∑ j, (rate r d j:ℂ) * (z j-1) := by
  simp only [rate,NNReal.coe_sum,Complex.ofReal_sum,sum_mul]
  rw [sum_comm (s := (univ : Finset κ))]
  apply sum_congr rfl
  intro i _
  have h (l : κ) :
      (∑ j, ((if j = l then r i/2 else 0 : ℝ≥0):ℂ) * (z j-1)) = (r i:ℂ)/2*(z l-1) := by
    rw [sum_eq_single l]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp only [NNReal.coe_add,Complex.ofReal_add,add_mul,sum_add_distrib,h,mid]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℕ} {r : ι → ℝ≥0}

omit [IsProbabilityMeasure P] in
lemma counts_pgf (mX : ∀ i, Measurable (X i))
    (hX : P.map (fun ω i => X i ω) = Measure.pi (fun i => poissonMeasure (r i)))
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∫ ω, ∏ i, z i ^ X i ω ∂P) = Complex.exp (∑ i, (r i:ℂ)*(z i-1)) := by
  let t (x : ι → ℕ) := ∏ i, z i ^ x i
  have m := measurable_pi_lambda _ mX
  have mt : Measurable t := measurable_of_countable _
  have he : (∫ x, t x ∂Measure.pi (fun i => poissonMeasure (r i))) =
      ∏ i, ∫ x, z i ^ x ∂poissonMeasure (r i) :=
    @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => ℕ) (fun i n => z i ^ n)
      (fun i => MeasureSpace.mk (poissonMeasure (r i)))
      (fun i => inferInstanceAs (SigmaFinite (poissonMeasure (r i))))
  change (∫ ω, t (fun i => X i ω) ∂P) = _
  rw [← integral_map m.aemeasurable mt.aestronglyMeasurable,hX,he,Complex.exp_sum]
  exact prod_congr rfl fun i _ => PPP.poisson_pgf _ (hz i)

lemma paint_pgf (mX : ∀ i, Measurable (X i))
    (hX : P.map (fun ω i => X i ω) = Measure.pi (fun i => poissonMeasure (r i)))
    (d : ι → Bool → κ) {z : κ → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    (∫ w, ∏ j, z j ^ paint X d j w ∂P.prod (marks ι)) =
      ∏ j, Complex.exp ((rate r d j:ℂ)*(z j-1)) := by
  have hi : Integrable (fun w => ∏ j, z j ^ paint X d j w) (P.prod (marks ι)) := by
    refine PPP.integrable_bounded (Finset.measurable_prod _ (fun j _ =>
      (measurable_of_countable (fun k : ℕ => z j ^ k)).comp (paint_measurable mX d j))) ?_
    exact fun w => (Finset.norm_prod_le _ _).trans
      (prod_le_one (fun _ _ => norm_nonneg _) fun j _ => PPP.norm_pow_one (hz j) _)
  rw [integral_prod _ hi]
  simp only [paint,tally_pgf]
  rw [counts_pgf mX hX (mid_bound d hz),groups,Complex.exp_sum]

lemma marginal_pgf (mX : ∀ i, Measurable (X i))
    (hX : P.map (fun ω i => X i ω) = Measure.pi (fun i => poissonMeasure (r i)))
    (d : ι → Bool → κ) (j : κ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∫ w, z ^ paint X d j w ∂P.prod (marks ι)) = Complex.exp ((rate r d j:ℂ)*(z-1)) := by
  let v := fun k => if k = j then z else 1
  have hv (k) : ‖v k‖ ≤ 1 := by unfold v; split <;> simp [hz]
  have he (w : Ω × Marks ι) : (∏ k, v k ^ paint X d k w) = z ^ paint X d j w := by
    rw [prod_eq_single j] <;> simp_all only [v,ite_true,mem_univ,not_true_eq_false,IsEmpty.forall_iff]
    intro k _ hk
    simp [hk]
  have h := paint_pgf mX hX d hv
  simp_rw [he] at h
  rw [prod_eq_single j] at h
  · simpa [v] using h
  · intro k _ hk
    simp [v,hk]
  · simp

theorem paint_law (mX : ∀ i, Measurable (X i))
    (hX : P.map (fun ω i => X i ω) = Measure.pi (fun i => poissonMeasure (r i)))
    (d : ι → Bool → κ) (j : κ) :
    (P.prod (marks ι)).map (paint X d j) = poissonMeasure (rate r d j) := by
  have hm := (paint_measurable mX d j).aemeasurable (μ := P.prod (marks ι))
  letI := isProbabilityMeasure_map hm
  apply PPP.poisson_of_pgf
  intro z hz
  rw [integral_map hm (measurable_of_countable _).aestronglyMeasurable]
  exact marginal_pgf mX hX d j hz

theorem paint_indep (mX : ∀ i, Measurable (X i))
    (hX : P.map (fun ω i => X i ω) = Measure.pi (fun i => poissonMeasure (r i)))
    (d : ι → Bool → κ) : iIndepFun (paint X d) (P.prod (marks ι)) := by
  apply PPP.independent_of_pgf (paint_measurable mX d)
  intro z hz
  rw [paint_pgf mX hX d hz]
  exact prod_congr rfl fun j _ => (marginal_pgf mX hX d j (hz j)).symm

end
end FirstBatch.IV.Poisson.ItemColor
