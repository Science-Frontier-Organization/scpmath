import FirstBatch.IV.PPPWindow

/-! # An arbitrary finite Poisson window, Appendix A.3

The count characterization is used here on an arbitrary measurable
space. For the paper's planar process every field follows from its
avoidance probabilities. -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def tally (D : Set E) (C : Finset E) : ℕ := (C.filter fun p => p ∈ D).card
def emptyOn (D : Set E) (C : Finset E) : Prop := ∀ p ∈ C, p ∉ D

def tests (W : Set E) : Set (Set (Finset E)) :=
  {U | ∃ D : Set E, MeasurableSet D ∧ D ⊆ W ∧ U = {C | emptyOn D C}}

def space (W : Set E) := MeasurableSpace.generateFrom (tests W)

omit [MeasurableSpace E] in
lemma emptyOn_iff (D : Set E) (C : Finset E) : emptyOn D C ↔ tally D C = 0 := by
  rw [tally,card_eq_zero,filter_eq_empty_iff]
  exact ⟨fun h _ hp => h _ hp,fun h _ hp => h hp⟩

lemma pi_tests (W : Set E) : IsPiSystem (tests W) := by
  rintro _ ⟨D,mD,hD,rfl⟩ _ ⟨B,mB,hB,rfl⟩ _
  refine ⟨D ∪ B,mD.union mB,Set.union_subset hD hB,?_⟩
  ext C
  simp [emptyOn,not_or,forall_and]

lemma univ_test (W : Set E) : Set.univ ∈ tests W := by
  refine ⟨∅,MeasurableSet.empty,Set.empty_subset _,?_⟩
  ext C
  simp [emptyOn]

structure Window (P : Measure Ω) (X : Ω → Finset E) (ν : Measure E) (W : Set E) : Prop where
  finite : ν W ≠ ⊤
  measurable : ∀ {D}, MeasurableSet D → D ⊆ W → Measurable (fun ω => tally D (X ω))
  poisson : ∀ {D}, MeasurableSet D → D ⊆ W →
    P.map (fun ω => tally D (X ω)) = poissonMeasure (ν D).toNNReal
  disjoint : ∀ {D B}, MeasurableSet D → D ⊆ W → MeasurableSet B → B ⊆ W → Disjoint D B →
    IndepFun (fun ω => tally D (X ω)) (fun ω => tally B (X ω)) P

variable {P : Measure Ω} {X : Ω → Finset E} {ν : Measure E} {W D B : Set E}

lemma Window.sub_finite (h : Window P X ν W) (hD : D ⊆ W) : ν D ≠ ⊤ :=
  ne_top_of_le_ne_top h.finite (measure_mono hD)

lemma Window.avoid_measurable (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W) :
    MeasurableSet {ω | emptyOn D (X ω)} := by
  simp_rw [emptyOn_iff]
  exact h.measurable mD hD (measurableSet_singleton 0)

lemma Window.map_measurable (h : Window P X ν W) : Measurable[_,space W] X := by
  apply measurable_generateFrom
  rintro _ ⟨D,mD,hD,rfl⟩
  exact h.avoid_measurable mD hD

lemma Window.insert_measurable (h : Window P X ν W) :
    Measurable[_,space W] (fun v : E × Ω => insert v.1 (X v.2)) := by
  apply measurable_generateFrom
  rintro _ ⟨D,mD,hD,rfl⟩
  have he : (fun v : E × Ω => insert v.1 (X v.2)) ⁻¹' {C | emptyOn D C} =
      Dᶜ ×ˢ {ω | emptyOn D (X ω)} := by
    ext v
    simp [emptyOn]
  rw [he]
  exact mD.compl.prod (h.avoid_measurable mD hD)

lemma Window.first_moment (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W) :
    Integrable (fun ω => (tally D (X ω):ℝ)) P ∧
    (∫ ω, (tally D (X ω):ℝ) ∂P) = ν.real D := by
  have m := (h.measurable mD hD).aemeasurable (μ := P)
  have f := (measurable_of_countable (fun i : ℕ => (i:ℝ))).aestronglyMeasurable
    (μ := P.map (fun ω => tally D (X ω)))
  refine ⟨(integrable_map_measure f m).mp ?_,?_⟩
  · rw [h.poisson mD hD]
    exact (PPP.poisson_first_moment _).1
  · rw [← integral_map m f,h.poisson mD hD,(PPP.poisson_first_moment _).2,
      ENNReal.coe_toNNReal_eq_toReal]
    rfl

omit [MeasurableSpace E] in
lemma tally_diff (D : Set E) {C : Finset E} (hc : emptyOn B C) :
    tally D C = tally (D \ B) C := by
  unfold tally
  congr 1
  ext p
  simp only [mem_filter,Set.mem_diff]
  exact ⟨fun h => ⟨h.1,h.2,hc p h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem Window.avoid_integral [IsProbabilityMeasure P] (h : Window P X ν W)
    (mD : MeasurableSet D) (hD : D ⊆ W) (mB : MeasurableSet B) (hB : B ⊆ W)
    {g : ℕ → ℝ} (hi : Integrable (fun ω => g (tally (D \ B) (X ω))) P) :
    (∫ ω in {ω | emptyOn B (X ω)}, g (tally D (X ω)) ∂P) =
      (∫ ω, g (tally (D \ B) (X ω)) ∂P) * P.real {ω | emptyOn B (X ω)} := by
  let S := {ω | emptyOn B (X ω)}
  have ms : MeasurableSet S := h.avoid_measurable mB hB
  have he : S.indicator (fun ω => g (tally D (X ω))) =
      fun ω => g (tally (D \ B) (X ω)) * S.indicator (1 : Ω → ℝ) ω := by
    funext ω
    by_cases hw : ω ∈ S
    · rw [Set.indicator_of_mem hw,Set.indicator_of_mem hw,tally_diff D (show emptyOn B (X ω) from hw)]
      simp
    · simp [hw]
  have hd : Disjoint (D \ B) B := Set.disjoint_left.mpr fun _ hx => hx.2
  have hj := h.disjoint (mD.diff mB) (Set.diff_subset.trans hD) mB hB hd
  let j := fun n : ℕ => if n = 0 then (1:ℝ) else 0
  have hf : S.indicator (1 : Ω → ℝ) = j ∘ (fun ω => tally B (X ω)) := by
    funext ω
    simp [S,j,Set.indicator,emptyOn_iff]
  have hh : IndepFun (fun ω => g (tally (D \ B) (X ω))) (S.indicator (1 : Ω → ℝ)) P := by
    rw [hf]
    exact hj.comp (measurable_of_countable g) (measurable_of_countable j)
  have hs : Integrable (S.indicator (1 : Ω → ℝ)) P := (integrable_const _).indicator ms
  rw [← integral_indicator ms,he,hh.integral_mul' hi.1 hs.1,integral_indicator_one ms]

theorem pair_indep [IsProbabilityMeasure P] {A : ℕ → Ω → Cloud} {ρ : Measure Plane}
    (h : Process P A ρ) (hr : Intensity ρ) {N : ℕ} {D B : Set Plane}
    (mD : MeasurableSet D) (hD : D ⊆ triangle N) (mB : MeasurableSet B)
    (hB : B ⊆ triangle N) (hd : Disjoint D B) :
    IndepFun (fun ω => countIn D (A N ω)) (fun ω => countIn B (A N ω)) P := by
  let U := fun i : Bool => if i then D else B
  have hm (i) : MeasurableSet (U i) := by cases i; exact mB; exact mD
  have ht (i) : U i ⊆ triangle N := by cases i; exact hB; exact hD
  have hu : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    cases i <;> cases j <;> simp only [U,if_true,if_false,Bool.false_eq_true] <;>
      first | contradiction | exact hd | exact hd.symm
  have hh := (h.counts_independent hr hm ht hu).indepFun (by decide : true ≠ false)
  simpa only [U,if_true,if_false,Bool.false_eq_true] using hh

theorem planar [IsProbabilityMeasure P] {A : ℕ → Ω → Cloud} {ρ : Measure Plane}
    (h : Process P A ρ) (hr : Intensity ρ) (N : ℕ) : Window P (A N) ρ (triangle N) where
  finite := PPP.triangle_finite ⟨ρ,hr⟩ N
  measurable mD hD := h.count_measurable mD hD
  poisson mD hD := h.count_law hr mD hD
  disjoint mD hD mB hB hd := pair_indep h hr mD hD mB hB hd

end
end FirstBatch.IV.Poisson.AddOne
