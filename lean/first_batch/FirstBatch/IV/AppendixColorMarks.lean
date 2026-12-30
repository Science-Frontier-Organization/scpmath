import FirstBatch.IV.PPPIndependent
import Mathlib.Probability.Distributions.Uniform

/-! # Appendix C.3. Independent fair colours of distinctly labelled items

Within a rectangle with k items, their labels are the rectangle and an
integer less than k. The mark stream is independent of all point counts.
The tally is unchanged in law under any relabelling within a rectangle.
-/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical
noncomputable section

abbrev Label (ι : Type*) := Σ _ : ι, ℕ
abbrev Marks (ι : Type*) := Label ι → Bool

def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance coin_prob : IsProbabilityMeasure coin := by unfold coin; infer_instance

def marks (ι : Type*) : Measure (Marks ι) := Measure.infinitePi (fun _ => coin)
instance marks_prob (ι : Type*) : IsProbabilityMeasure (marks ι) := by unfold marks; infer_instance

lemma coin_mass (s : Bool) : coin.real {s} = 1/2 := by
  rw [Measure.real,coin,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  norm_num

lemma coin_avg (f : Bool → ℂ) : (∫ s, f s ∂coin) = (f true + f false)/2 := by
  rw [integral_fintype _ (Integrable.of_finite),Fintype.sum_bool,coin_mass,coin_mass,
    Complex.real_smul,Complex.real_smul]
  push_cast
  ring

variable {ι κ : Type*} [Fintype ι]

def labels (K : ι → ℕ) : Finset (Label ι) := univ.sigma fun i => range (K i)

def tally (K : ι → ℕ) (d : ι → Bool → κ) (j : κ) (z : Marks ι) : ℕ :=
  ∑ a ∈ labels K, if j = d a.1 (z a) then 1 else 0

def mid (d : ι → Bool → κ) (z : κ → ℂ) (i : ι) := (z (d i true) + z (d i false))/2

omit [Fintype ι] in
lemma mid_bound (d : ι → Bool → κ) {z : κ → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) (i : ι) :
    ‖mid d z i‖ ≤ 1 := by
  rw [mid,norm_div]
  norm_num
  linarith [norm_add_le (z (d i true)) (z (d i false)),hz (d i true),hz (d i false)]

lemma tally_measurable (K : ι → ℕ) (d : ι → Bool → κ) (j : κ) :
    Measurable (tally K d j) := by
  unfold tally
  refine Finset.measurable_sum _ fun a _ => ?_
  exact (measurable_of_countable (fun s => if j = d a.1 s then 1 else (0:ℕ))).comp
    (measurable_pi_apply a)

lemma tally_pgf [Fintype κ] (K : ι → ℕ) (d : ι → Bool → κ) (z : κ → ℂ) :
    (∫ x, ∏ j, z j ^ tally K d j x ∂marks ι) = ∏ i, mid d z i ^ K i := by
  have he (x : Marks ι) : (∏ j, z j ^ tally K d j x) =
      ∏ a ∈ labels K, z (d a.1 (x a)) := by
    simp only [tally,← prod_pow_eq_pow_sum]
    rw [prod_comm]
    exact prod_congr rfl fun a _ => by simp [ite_pow]
  simp_rw [he]
  rw [marks,PPP.product_mean (fun _ => coin) (labels K)
    (fun a s => z (d a.1 s)) (fun _ => measurable_of_countable _),labels,prod_sigma]
  simp only [coin_avg,mid,prod_const,card_range]

variable {Ω : Type*} [MeasurableSpace Ω] {X : ι → Ω → ℕ}

def paint (X : ι → Ω → ℕ) (d : ι → Bool → κ) (j : κ) (w : Ω × Marks ι) : ℕ :=
  tally (fun i => X i w.1) d j w.2

lemma paint_measurable (mX : ∀ i, Measurable (X i)) (d : ι → Bool → κ) (j : κ) :
    Measurable (paint X d j) :=
  PPP.measurable_choice (measurable_pi_lambda _ fun i => (mX i).comp measurable_fst)
    (fun K w => tally K d j w.2) (fun _ => (tally_measurable ..).comp measurable_snd)

end
end FirstBatch.IV.Poisson.ItemColor
