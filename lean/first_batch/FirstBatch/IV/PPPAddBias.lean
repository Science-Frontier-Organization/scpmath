import FirstBatch.IV.PPPAddWindow

/-! # Weighting by the number of points equals inserting a point -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : Ω → Finset E} {ν : Measure E} {W D B : Set E}

def weighted (P : Measure Ω) (L : Ω → ℝ) := P.withDensity (fun ω => ENNReal.ofReal (L ω))

lemma weighted_apply {L : Ω → ℝ} (hL : ∀ ω, 0 ≤ L ω) (iL : Integrable L P)
    {S : Set Ω} (mS : MeasurableSet S) :
    weighted P L S = ENNReal.ofReal (∫ ω in S, L ω ∂P) := by
  rw [weighted,withDensity_apply _ mS,ofReal_integral_eq_lintegral_ofReal iL.integrableOn
    (ae_of_all _ hL)]

lemma weighted_finite {L : Ω → ℝ} (hL : ∀ ω, 0 ≤ L ω) (iL : Integrable L P) :
    IsFiniteMeasure (weighted P L) where
  measure_univ_lt_top := by rw [weighted_apply hL iL MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

lemma weighted_integral {L : Ω → ℝ} (mL : Measurable L) (hL : ∀ ω, 0 ≤ L ω)
    (g : Ω → ℝ) :
    (∫ ω, g ω ∂weighted P L) = ∫ ω, L ω * g ω ∂P := by
  rw [weighted,integral_withDensity_eq_integral_toReal_smul mL.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hL _)]

lemma weighted_integrable {L : Ω → ℝ} (mL : Measurable L) (hL : ∀ ω, 0 ≤ L ω)
    (g : Ω → ℝ) :
    Integrable g (weighted P L) ↔ Integrable (fun ω => L ω * g ω) P := by
  rw [weighted,integrable_withDensity_iff_integrable_smul' mL.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hL _)]

def count (X : Ω → Finset E) (D : Set E) (ω : Ω) : ℝ := tally D (X ω)

lemma Window.count_measurable (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W) :
    Measurable (count X D) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (h.measurable mD hD)

omit [MeasurableSpace Ω] [MeasurableSpace E] in
lemma count_nonneg (X : Ω → Finset E) (D : Set E) (ω : Ω) : 0 ≤ count X D ω := Nat.cast_nonneg _

variable [IsProbabilityMeasure P]

lemma Window.weighted_avoid (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W)
    (mB : MeasurableSet B) (hB : B ⊆ W) :
    weighted P (count X D) {ω | emptyOn B (X ω)} =
      ν (D \ B) * P {ω | emptyOn B (X ω)} := by
  have hi := (h.first_moment mD hD).1
  have hd : D \ B ⊆ W := Set.diff_subset.trans hD
  obtain ⟨hi',he⟩ := h.first_moment (mD.diff mB) hd
  rw [weighted_apply (count_nonneg X D) hi (h.avoid_measurable mB hB)]
  have hf := h.avoid_integral mD hD mB hB (g := fun n => (n:ℝ)) hi'
  rw [he] at hf
  unfold count
  rw [hf,ENNReal.ofReal_mul measureReal_nonneg,Measure.real,Measure.real,
    ENNReal.ofReal_toReal (h.sub_finite hd),ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Mecke's formula in distributional form. No restrictions on H are needed
until an integral is taken. -/
theorem Window.mecke_measure (h : Window P X ν W) (mD : MeasurableSet D) (hD : D ⊆ W) :
    @Measure.map _ _ _ (space W) X (weighted P (count X D)) =
    @Measure.map _ _ _ (space W) (fun v : E × Ω => insert v.1 (X v.2))
      ((ν.restrict D).prod P) := by
  letI := space W
  haveI : IsFiniteMeasure (weighted P (count X D)) :=
    weighted_finite (count_nonneg X D) (h.first_moment mD hD).1
  refine Measure.ext_of_generateFrom_of_iUnion (tests W) (fun _ => Set.univ)
    rfl (pi_tests W) (Set.eq_univ_of_forall (fun _ => Set.mem_iUnion.mpr ⟨0,Set.mem_univ _⟩))
    (fun _ => univ_test W) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨B,mB,hB,rfl⟩
  have ms : MeasurableSet {C | emptyOn B C} :=
    MeasurableSpace.measurableSet_generateFrom (s := tests W) ⟨B,mB,hB,rfl⟩
  rw [Measure.map_apply h.map_measurable ms,Measure.map_apply h.insert_measurable ms]
  have he : (fun v : E × Ω => insert v.1 (X v.2)) ⁻¹' {C | emptyOn B C} =
      Bᶜ ×ˢ {ω | emptyOn B (X ω)} := by
    ext v
    simp [emptyOn]
  rw [he,Measure.prod_prod,Measure.restrict_apply mB.compl,Set.inter_comm]
  exact h.weighted_avoid mD hD mB hB

end
end FirstBatch.IV.Poisson.AddOne
