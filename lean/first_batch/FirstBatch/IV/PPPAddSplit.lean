import FirstBatch.IV.PPPAddCount

/-! # Partitioning finitely many measurable tests into disjoint cells -/

namespace FirstBatch.IV.Poisson.AddOne.General
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical ENNReal
noncomputable section

universe u
variable {E ι : Type u} {Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

abbrev Test (ν : Measure E) := {B : Set E // MeasurableSet B ∧ ν B ≠ ⊤}
abbrev Record (ν : Measure E) := Test ν → ℕ

/-- Finite-intensity counts of a random measure. Versions can be chosen
separately for each test. Only ordinary Poisson laws and independence of
disjoint counts are imposed beyond measurability and the counting property. -/
structure Counts (P : Measure Ω) (ν : Measure E) (X : Ω → Record ν) : Prop where
  measurable : Measurable X
  realizes : ∃ K : Ω → Measure E, ∀ B : Test ν, ∀ᵐ ω ∂P, (X ω B:ℝ≥0∞) = K ω B.val
  poisson : ∀ B, P.map (fun ω => X ω B) = poissonMeasure (ν B.val).toNNReal
  indep : ∀ {κ : Type u} [Fintype κ] (F : κ → Test ν),
    Pairwise (fun i j => Disjoint (F i).val (F j).val) →
    iIndepFun (fun i ω => X ω (F i)) P

variable {P : Measure Ω} {ν : Measure E} {X : Ω → Record ν}

def insertPoint (X : Ω → Record ν) (v : E × Ω) : Record ν :=
  fun B => X v.2 B + if v.1 ∈ B.val then 1 else 0

lemma Counts.insert_measurable (h : Counts P ν X) : Measurable (insertPoint X) := by
  refine measurable_pi_lambda _ fun B => ?_
  exact ((measurable_pi_apply B).comp (h.measurable.comp measurable_snd)).add
    (Measurable.ite (measurable_fst B.prop.1) measurable_const measurable_const)

def tag (F : ι → Test ν) (z : E) (i : ι) := if z ∈ (F i).val then true else false

lemma tag_measurable (F : ι → Test ν) : Measurable (tag F) :=
  measurable_pi_lambda _ fun i => Measurable.ite (F i).prop.1 measurable_const measurable_const

variable [Fintype ι]

def sector (F : ι → Test ν) (σ : ι → Bool) : Test ν :=
  ⟨(⋃ i, (F i).val) ∩ tag F ⁻¹' {σ},
    (MeasurableSet.iUnion fun i => (F i).prop.1).inter
      (tag_measurable F (measurableSet_singleton σ)), by
    apply ne_top_of_le_ne_top _ (measure_mono Set.inter_subset_left)
    have hk : ν (⋃ i, (F i).val) ≤ ∑ i, ν (F i).val := by
      simpa using measure_biUnion_finset_le (μ := ν) univ (fun i => (F i).val)
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun i _ => (F i).prop.2) hk⟩

lemma sectors_disjoint (F : ι → Test ν) :
    Pairwise (fun σ τ => Disjoint (sector F σ).val (sector F τ).val) := by
  intro σ τ hst
  exact Set.disjoint_left.mpr fun z hz h'z =>
    hst ((show tag F z = σ from hz.2).symm.trans (show tag F z = τ from h'z.2))

def picked (i : ι) : Finset (ι → Bool) := univ.filter (fun σ => σ i = true)

lemma sectors_union (F : ι → Test ν) (i : ι) :
    (F i).val = ⋃ σ ∈ picked i, (sector F σ).val := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · intro hz
    refine ⟨tag F z,mem_filter.mpr ⟨mem_univ _,?_⟩,Set.mem_iUnion.mpr ⟨i,hz⟩,rfl⟩
    simp [tag,hz]
  · rintro ⟨σ,hσ,hz⟩
    have h₁ := (mem_filter.mp hσ).2
    rw [← show tag F z = σ from hz.2] at h₁
    simpa [tag] using h₁

def combine (x : (ι → Bool) → ℕ) (i : ι) : ℕ := ∑ σ ∈ picked i, x σ

def bump (σ : ι → Bool) (x : ι → ℕ) (i : ι) : ℕ := x i + if σ i then 1 else 0

lemma combine_up (σ : ι → Bool) (x : (ι → Bool) → ℕ) :
    combine (up σ x) = bump σ (combine x) := by
  funext i
  simp only [combine,bump,up,sum_add_distrib,add_right_inj]
  by_cases h : σ i = true
  · have hσ : σ ∈ picked i := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [sum_eq_single_of_mem σ hσ,if_pos rfl,if_pos h]
    intro τ _ hτ
    exact if_neg hτ.symm
  · rw [if_neg h]
    apply sum_eq_zero
    intro τ hτ
    apply if_neg
    intro e
    subst τ
    exact h (mem_filter.mp hτ).2

def coordinates (X : Ω → Record ν) (F : ι → Test ν) (ω : Ω) (i : ι) := X ω (F i)

lemma Counts.recombine (h : Counts P ν X) (F : ι → Test ν) :
    coordinates X F =ᵐ[P] combine ∘ coordinates X (sector F) := by
  obtain ⟨K,hK⟩ := h.realizes
  have ha (i : ι) : ∀ᵐ ω ∂P,
      X ω (F i) = ∑ σ ∈ picked i, X ω (sector F σ) := by
    have hb : ∀ᵐ ω ∂P, ∀ σ, (X ω (sector F σ) : ℝ≥0∞) = K ω (sector F σ).val :=
      ae_all_iff.mpr fun σ => hK (sector F σ)
    filter_upwards [hb,hK (F i)] with ω hω hi
    apply (Nat.cast_injective (R := ℝ≥0∞))
    rw [Nat.cast_sum,hi,sectors_union F i,measure_biUnion_finset
      (fun _ _ _ _ hne => sectors_disjoint F hne) (fun σ _ => (sector F σ).prop.1)]
    exact sum_congr rfl fun σ _ => (hω σ).symm
  filter_upwards [ae_all_iff.mpr ha] with ω hw
  exact funext hw

omit [Fintype ι] in
lemma Counts.coordinates_measurable (h : Counts P ν X) (F : ι → Test ν) :
    Measurable (coordinates X F) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply (F i)).comp h.measurable

lemma Counts.sector_law [IsProbabilityMeasure P] (h : Counts P ν X) (F : ι → Test ν) :
    P.map (coordinates X (sector F)) =
      Measure.pi (fun σ => poissonMeasure (ν (sector F σ).val).toNNReal) := by
  have hi := h.indep (sector F) (sectors_disjoint F)
  have hm (σ) : AEMeasurable (fun ω => X ω (sector F σ)) P :=
    ((measurable_pi_apply _).comp h.measurable).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm] at hi
  exact hi.trans (congrArg Measure.pi (funext fun σ => h.poisson (sector F σ)))

end
end FirstBatch.IV.Poisson.AddOne.General
