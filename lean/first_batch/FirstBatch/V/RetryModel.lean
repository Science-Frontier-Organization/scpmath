import FirstBatch.V.Kernel
import FirstBatch.V.Adaptive

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

/-! One latent draw (q,Y) per unit. Draw the time conditionally on q
alone, so even q=0 retains its latent outcome. -/
abbrev Latent := I × I
abbrev Record := Latent × ℕ
abbrev UnitDraw := Record × I
abbrev History := ℕ → UnitDraw

def propensities (P : Measure Latent) := P.map Prod.fst
def mean (P : Measure Latent) := ∫ x, (x.2:ℝ) ∂P
def reveal (x : Record) : Case := (x.2,x.1.2)
def erase (x : UnitDraw) : Trial := (reveal x.1,x.2)
abbrev observe := stream erase
abbrev qAt (w : History) (i : ℕ) := (w i).1.1.1
abbrev delay (w : History) (i : ℕ) := (w i).1.2

@[fun_prop] theorem meas_reveal : Measurable reveal :=
  measurable_snd.prodMk measurable_fst.snd
@[fun_prop] theorem meas_erase : Measurable erase :=
  (meas_reveal.comp measurable_fst).prodMk measurable_snd
@[fun_prop] theorem meas_observe : Measurable observe := stream_meas meas_erase
theorem meas_q (i : ℕ) : Measurable (fun w : History => qAt w i) :=
  (measurable_pi_apply i).fst.fst.fst
theorem meas_delay (i : ℕ) : Measurable (fun w : History => delay w i) :=
  (measurable_pi_apply i).fst.snd

def Geometric (κ : Kernel I ℕ) : Prop :=
  ∀ q : I, ∀ j : ℕ, 0 < j → (κ q).real {j} =
    (q:ℝ) * (κ q).real {t | j ≤ t ∨ t = 0}

variable (κ : Kernel I ℕ) [IsMarkovKernel κ]

abbrev waitKernel : Kernel Latent ℕ := κ.comap (Prod.fst : Latent → I) measurable_fst
abbrev joint (P : Measure Latent) := P ⊗ₘ waitKernel κ
abbrev sample (P : Measure Latent) := (joint κ P).prod (volume : Measure I)
abbrev experiment (P : Measure Latent) [IsProbabilityMeasure P] := iid (sample κ P)
def induced (P : Measure Latent) := (joint κ P).map reveal

variable (P : Measure Latent) [IsProbabilityMeasure P]

instance induced_prob : IsProbabilityMeasure (induced κ P) :=
  ⟨by rw [induced,Measure.map_apply meas_reveal MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem observe_law :
    MeasurePreserving observe (experiment κ P) (dataLaw (induced κ P)) :=
  stream_law ((show MeasurePreserving reveal (joint κ P) (induced κ P) from
    ⟨meas_reveal,rfl⟩).prod (MeasurePreserving.id _))

theorem induced_mean : target (induced κ P) = mean P := by
  have e : MeasurePreserving Prod.fst (joint κ P) P :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  rw [target,induced,integral_map meas_reveal.aemeasurable measurable_outcome.aestronglyMeasurable]
  exact pull e (show Measurable (fun x : Latent => (x.2:ℝ)) from
    measurable_subtype_coe.comp measurable_snd)

theorem induced_costs :
    marginal (induced κ P) = (propensities P).bind κ := by
  ext s hs
  rw [marginal,induced,Measure.map_map measurable_fst meas_reveal,
    Measure.map_apply (measurable_fst.comp meas_reveal) hs,
    Measure.compProd_apply ((measurable_fst.comp meas_reveal) hs),
    Measure.bind_apply hs κ.measurable.aemeasurable,propensities,
    lintegral_map (κ.measurable_coe hs) measurable_fst]
  rfl

variable (ν : Measure I) [IsProbabilityMeasure ν] (p : Profile I)

abbrev signs := ((p.tilt ν).attach (waitKernel κ) (fun _ => rfl)).seed

theorem signs_law : MeasurePreserving (signs κ ν p).all
    (experiment κ (p.law ν)) (experiment κ (p.neg.law ν)) :=
  stream_law ((map_compProd_left (waitKernel κ) (p.turn_law ν) (fun _ => rfl)).prod
    (MeasurePreserving.id _))

theorem population_mean : mean (p.law ν) = 1/2 + ∫ q, p.bias q ∂ν := p.response ν
theorem other_mean : mean (p.neg.law ν) = 1/2 - ∫ q, p.bias q ∂ν := by
  rw [population_mean]
  simp [Profile.neg,sub_eq_add_neg,integral_neg]
omit [IsProbabilityMeasure ν] in
theorem marginal_law : propensities (p.law ν) = ν := (p.first_law ν).map_eq

theorem bern_cond (g : UnitDraw → ℝ) (t : Test g) :
    (∫ x, g x ∂sample κ (p.law ν)) =
    ∫ x, ∫ u : I, ∫ n, g ((x,n),u) ∂κ x.1 ∂volume ∂p.law ν := by
  rw [integral_prod _ (t.int _)]
  have b := (t.int (sample κ (p.law ν))).integral_prod_left
  rw [Measure.integral_compProd b]
  congr 1
  funext x
  have z : Test (fun y : ℕ × I => g ((x,y.1),y.2)) :=
    t.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact integral_integral_swap (z.int ((κ x.1).prod volume))

end Retry

end
end FirstBatch.V
