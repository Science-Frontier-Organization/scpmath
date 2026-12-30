import FirstBatch.V.BernLaw
import FirstBatch.V.Identification
import FirstBatch.V.Comparison

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped unitInterval
open Real

variable {μ : Measure α} [IsProbabilityMeasure μ]

/-- Tensor a one-case experiment with independent private randomization.
The strategy can use the entire seed stream before it takes any action. -/
def Tilt.seed (d : Tilt μ) : Tilt (μ.prod (volume : Measure I)) where
  τ x := (d.τ x.1,x.2)
  measurable := (d.measurable.comp measurable_fst).prodMk measurable_snd
  involutive x := by simp [d.involutive _]
  L x := d.L x.1
  K x := d.K x.1
  testL := d.testL.comp measurable_fst
  testK := d.testK.comp measurable_fst
  change f t := by
    have a := ((d.testL.comp (measurable_fst : Measurable (Prod.fst : α × I → α))).neg.exponential.mul t)
    have b := t.comp ((d.measurable.comp measurable_fst).prodMk measurable_snd)
    erw [integral_prod_symm _ (a.int _),integral_prod_symm _ (b.int _)]
    congr 1
    funext u
    exact d.change _ (t.comp (measurable_id.prodMk (show Measurable (fun _ : α => u) from measurable_const)))
  center f t h := by
    have a := t.mul (d.testL.comp measurable_fst)
    have b := t.mul (d.testK.comp measurable_fst)
    erw [integral_prod_symm _ (a.int _),integral_prod_symm _ (b.int _)]
    congr 1
    funext u
    exact d.center _ (t.comp (measurable_id.prodMk (show Measurable (fun _ : α => u) from measurable_const)))
      (fun x => h (x,u))

namespace Profile

variable (p : Profile α) (F : Measure α) [IsProbabilityMeasure F]

theorem with_seed :
    MeasurePreserving (p.tilt F).seed.all
      (iid ((p.law F).prod (volume : Measure I)))
      (iid ((p.neg.law F).prod (volume : Measure I))) :=
  stream_law ((p.turn_law F).prod (MeasurePreserving.id _))

omit [IsProbabilityMeasure F] in
theorem first_law : MeasurePreserving Prod.fst (p.law F) F := by
  refine ⟨measurable_fst,?_⟩
  rw [law,Measure.map_map measurable_fst p.meas_draw]
  change (F.prod (volume : Measure I)).map Prod.fst = F
  simp

theorem response : (∫ x, (x.2:ℝ) ∂p.law F) = 1/2 + ∫ x, p.bias x ∂F := by
  have t : Test (fun x : α × I => (x.2:ℝ)) :=
    ⟨measurable_subtype_coe.comp measurable_snd,1,fun x =>
      (abs_of_nonneg x.2.2.1).le.trans x.2.2.2⟩
  have b : Test p.bias := ⟨p.meas,1/4,p.small⟩
  rw [p.expect F t]
  simp [plus]
  rw [integral_add (integrable_const _) (b.int _)]
  simp
end Profile

def costProfile (b : ℝ) : Profile ℕ where
  bias t := weight b t / 32
  meas := measurable_of_countable _
  small t := by
    have a := weight_range b t
    rw [abs_le]
    constructor <;> linarith

abbrev positive (F : Measure ℕ) (b : ℝ) := (costProfile b).law F
abbrev negative (F : Measure ℕ) (b : ℝ) := (costProfile b).neg.law F

variable (F : Measure ℕ) [IsProbabilityMeasure F] (b : ℝ)

theorem compatible_perturbations :
    Compatible F (positive F b) ∧ Compatible F (negative F b) :=
  ⟨⟨inferInstance,((costProfile b).first_law F).map_eq⟩,
    ⟨inferInstance,((costProfile b).neg.first_law F).map_eq⟩⟩

theorem positive_mean : target (positive F b) = 1/2 + rate b F / 32 := by
  unfold target outcome positive
  rw [(costProfile b).response F]
  exact congrArg (fun r => 1/2 + r) (integral_div 32 (weight b))

theorem negative_mean : target (negative F b) = 1/2 - rate b F / 32 := by
  unfold target outcome negative
  rw [(costProfile b).neg.response F]
  simp [Profile.neg,costProfile,integral_neg,integral_div,rate,sub_eq_add_neg]

abbrev signals := ((costProfile b).tilt F).seed

theorem cost_information (hb : 0 < b) (x : Trial) (ht : 0 < x.1.1) :
    (signals F b).K x ≤ (x.1.1:ℝ) / (64*b) := by
  have h := lemma31 ((costProfile b).small x.1.1)
  apply h.2.2.trans
  change 16*(weight b x.1.1 / 32)^2 ≤ _
  calc
    _ = weight b x.1.1 ^ 2 / 64 := by ring
    _ ≤ (↑x.1.1 / b) / 64 := by gcongr; exact weight_sq hb ht
    _ = _ := by ring

#print axioms cost_information

end
end FirstBatch.V
