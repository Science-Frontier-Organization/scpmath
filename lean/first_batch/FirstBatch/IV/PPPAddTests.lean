import FirstBatch.IV.PPPAddSplit

/-! # The Mecke law on all finite families of tests, including overlapping ones -/

namespace FirstBatch.IV.Poisson.AddOne.General
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical ENNReal
noncomputable section

universe u
variable {E ι : Type u} {Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure E} {X : Ω → Record ν}

def bias (P : Measure Ω) (X : Ω → Record ν) (B : Test ν) :=
  weighted P (fun ω => (X ω B:ℝ))

lemma bias_ac (P : Measure Ω) (X : Ω → Record ν) (B : Test ν) : bias P X B ≪ P :=
  withDensity_absolutelyContinuous _ _

lemma Counts.count_measurable (h : Counts P ν X) (B : Test ν) : Measurable (fun ω => X ω B) :=
  (measurable_pi_apply B).comp h.measurable

lemma Counts.first_moment (h : Counts P ν X) (B : Test ν) :
    Integrable (fun ω => (X ω B:ℝ)) P ∧ (∫ ω, (X ω B:ℝ) ∂P) = ν.real B.val := by
  have mm := (h.count_measurable B).aemeasurable (μ := P)
  have mg := (measurable_of_countable (fun n : ℕ => (n:ℝ))).aestronglyMeasurable
    (μ := P.map (fun ω => X ω B))
  refine ⟨(integrable_map_measure mg mm).mp ?_,?_⟩
  · rw [h.poisson B]
    exact (PPP.poisson_first_moment _).1
  · rw [← integral_map mm mg,h.poisson B,(PPP.poisson_first_moment _).2,
      ENNReal.coe_toNNReal_eq_toReal]
    rfl

lemma Counts.bias_finite (h : Counts P ν X) (B : Test ν) : IsFiniteMeasure (bias P X B) :=
  weighted_finite (fun _ => Nat.cast_nonneg _) (h.first_moment B).1

variable [Fintype ι]

lemma Counts.bias_sum (h : Counts P ν X) (F : ι → Test ν) (i : ι)
    {U : Set Ω} (mU : MeasurableSet U) :
    bias P X (F i) U = ∑ σ ∈ picked i, bias P X (sector F σ) U := by
  simp only [bias,weighted,withDensity_apply _ mU,ENNReal.ofReal_natCast]
  have hm (σ) (_ : σ ∈ picked i) : Measurable (fun ω => (X ω (sector F σ):ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp (h.count_measurable _)
  rw [← lintegral_finset_sum _ hm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (h.recombine F)] with ω hw
  exact (congrArg Nat.cast (congrFun hw i)).trans (Nat.cast_sum _ _)

omit [MeasurableSpace Ω] in
lemma insert_sector (X : Ω → Record ν) (F : ι → Test ν) (σ : ι → Bool)
    {z : E} (hz : z ∈ (sector F σ).val) (ω : Ω) :
    coordinates (insertPoint X) F (z,ω) = bump σ (coordinates X F ω) := by
  funext i
  rw [← show tag F z = σ from hz.2]
  simp [coordinates,insertPoint,bump,tag]

lemma Counts.insert_sum [IsProbabilityMeasure P] (h : Counts P ν X) (F : ι → Test ν) (i : ι)
    {U : Set (ι → ℕ)} (mU : MeasurableSet U) :
    ((ν.restrict (F i).val).prod P).map (coordinates (insertPoint X) F) U =
      ∑ σ ∈ picked i, ν (sector F σ).val * P.map (bump σ ∘ coordinates X F) U := by
  have hm : Measurable (coordinates (insertPoint X) F) := measurable_pi_lambda _
    (fun j => (measurable_pi_apply (F j)).comp h.insert_measurable)
  rw [Measure.map_apply hm mU,Measure.prod_apply (hm mU),sectors_union F i,
    lintegral_biUnion_finset (fun _ _ _ _ hne => sectors_disjoint F hne)
      (fun σ _ => (sector F σ).prop.1)]
  refine sum_congr rfl fun σ _ => ?_
  have hf : Measurable (bump σ ∘ coordinates X F) :=
    (measurable_of_countable _).comp (h.coordinates_measurable F)
  rw [Measure.map_apply hf mU,mul_comm]
  refine (lintegral_congr_ae ?_).trans
    ((lintegral_const _).trans (congrArg (fun x => _ * x) (Measure.restrict_apply_univ _)))
  filter_upwards [ae_restrict_mem (sector F σ).prop.1] with z hz
  apply congrArg P
  ext ω
  simp only [Set.mem_preimage,Function.comp_apply,insert_sector X F σ hz]

variable [IsProbabilityMeasure P]

theorem Counts.bias_sector (h : Counts P ν X) (F : ι → Test ν) (σ : ι → Bool) :
    (bias P X (sector F σ)).map (coordinates X F) =
      ν (sector F σ).val • P.map (bump σ ∘ coordinates X F) := by
  have mm := h.coordinates_measurable (sector F)
  have mc := measurable_of_countable (combine (ι := ι))
  have mh := weighted_shift (u := fun τ => ν (sector F τ).val) (fun τ => (sector F τ).prop.2)
    mm (h.sector_law F) σ
  have hn : (bias P X (sector F σ)).map (coordinates X (sector F)) =
      ν (sector F σ).val • P.map (up σ ∘ coordinates X (sector F)) := mh
  rw [Measure.map_congr ((bias_ac P X (sector F σ)).ae_eq (h.recombine F)),
    ← Measure.map_map mc mm,hn,Measure.map_smul,
    Measure.map_map mc ((measurable_of_countable (up σ)).comp mm)]
  apply congrArg (fun μ => ν (sector F σ).val • μ)
  apply Measure.map_congr
  filter_upwards [h.recombine F] with ω hw
  simp only [Function.comp_apply,combine_up] at hw ⊢
  rw [hw]

theorem Counts.test_law (h : Counts P ν X) (F : ι → Test ν) (i : ι) :
    (bias P X (F i)).map (coordinates X F) =
      ((ν.restrict (F i).val).prod P).map (coordinates (insertPoint X) F) := by
  ext U mU
  have hF := h.coordinates_measurable F
  rw [Measure.map_apply hF mU,h.bias_sum F i (hF mU),h.insert_sum F i mU]
  apply sum_congr rfl
  intro σ _
  rw [← Measure.map_apply hF mU,h.bias_sector F σ,Measure.smul_apply,smul_eq_mul]

end
end FirstBatch.IV.Poisson.AddOne.General
