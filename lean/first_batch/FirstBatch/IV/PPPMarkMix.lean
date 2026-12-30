import FirstBatch.IV.PPPMarkBox

/-! # Uniform mixtures of location laws and the distribution of a label -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Finset
open scoped Classical NNReal ENNReal
noncomputable section

section Mixtures
variable {α : Type*} [MeasurableSpace α] [Inhabited α] {s : Finset ℕ}

def mixture (s : Finset ℕ) (μ : ℕ → Measure α) : Measure α :=
  if s.Nonempty then (s.card:ℝ≥0∞)⁻¹ • ∑ j ∈ s, μ j
  else Measure.dirac default

lemma mixture_apply (μ : ℕ → Measure α) (hs : s.Nonempty) (D : Set α) :
    mixture s μ D = (s.card:ℝ≥0∞)⁻¹ * ∑ j ∈ s, μ j D := by
  rw [mixture,if_pos hs,Measure.smul_apply,Measure.finset_sum_apply,smul_eq_mul]

instance mixture_prob (s : Finset ℕ) (μ : ℕ → Measure α) [∀ j, IsProbabilityMeasure (μ j)] :
    IsProbabilityMeasure (mixture s μ) where
  measure_univ := by
    by_cases h : s.Nonempty
    · rw [mixture_apply μ h]
      simp only [measure_univ,sum_const,nsmul_eq_mul,mul_one]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast (card_pos.mpr h).ne') (by finiteness)
    · simp [mixture,h]

lemma mixture_real (μ : ℕ → Measure α) [∀ j, IsProbabilityMeasure (μ j)]
    (hs : s.Nonempty) (D : Set α) :
    (mixture s μ).real D = (s.card:ℝ)⁻¹ * ∑ j ∈ s, (μ j).real D := by
  rw [Measure.real,mixture_apply μ hs,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

lemma mixture_mean (s : Finset ℕ) (μ : ℕ → Measure α) [∀ j, IsProbabilityMeasure (μ j)]
    (D : Set α) : (s.card:ℝ) * (mixture s μ).real D = ∑ j ∈ s, (μ j).real D := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  rw [mixture_real μ h,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr h).ne'),
    one_mul]

lemma mixture_null (μ : ℕ → Measure α) (hs : s.Nonempty) {D : Set α}
    (h : ∀ j ∈ s, μ j D = 0) : mixture s μ D = 0 := by
  rw [mixture_apply μ hs,Finset.sum_eq_zero h,mul_zero]

end Mixtures

def discrete (s : Finset ℕ) : Measure ℕ := mixture s Measure.dirac

instance discrete_prob (s : Finset ℕ) : IsProbabilityMeasure (discrete s) := mixture_prob _ _

lemma discrete_singleton {s : Finset ℕ} (hs : s.Nonempty) (k : ℕ) :
    (discrete s).real {k} = if k ∈ s then (s.card:ℝ)⁻¹ else 0 := by
  rw [discrete,mixture_real _ hs]
  have he (j : ℕ) : (Measure.dirac j).real {k} = if j = k then 1 else 0 := by
    by_cases h : j = k <;> simp [Measure.real,Measure.dirac_apply,h]
  simp only [he]
  simp

def spread (b i : ℕ) (s : Finset ℕ) := mixture s (uniform b i)

instance spread_prob (b i : ℕ) (s : Finset ℕ) : IsProbabilityMeasure (spread b i s) :=
  mixture_prob _ _

lemma with_label {b : ℕ} (hb : 0 < b) (i j k : ℕ) (D : Set Plane) :
    uniform b i j (D ∩ {p | label b p = k}) = if j = k then uniform b i j D else 0 := by
  by_cases hj : j = k
  · rw [if_pos hj,uniform_apply hb,uniform_apply hb]
    have he : D ∩ {p | label b p = k} ∩ box b i j = D ∩ box b i j := by
      ext p
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(label_box hb h.2).trans hj⟩,h.2⟩⟩
    rw [he]
  · rw [if_neg hj,uniform_apply hb]
    have he : D ∩ {p | label b p = k} ∩ box b i j = ∅ :=
      Set.eq_empty_of_subset_empty fun _ h =>
        (hj ((label_box hb h.2).symm.trans h.1.2)).elim
    rw [he,measure_empty,mul_zero]

/-- Joint law of the mark and continuous position, before conditioning.
A nonempty admissible set is required only when the mark is used. -/
theorem spread_with_label {b : ℕ} (hb : 0 < b) (i : ℕ) {s : Finset ℕ}
    (hs : s.Nonempty) (k : ℕ) (D : Set Plane) :
    spread b i s (D ∩ {p | label b p = k}) =
      if k ∈ s then (s.card:ℝ≥0∞)⁻¹ * uniform b i k D else 0 := by
  rw [spread,mixture_apply _ hs]
  simp_rw [with_label hb]
  simp

lemma spread_label {b : ℕ} (hb : 0 < b) (i : ℕ) {s : Finset ℕ}
    (hs : s.Nonempty) (k : ℕ) :
    (spread b i s).real {p | label b p = k} = if k ∈ s then (s.card:ℝ)⁻¹ else 0 := by
  have h := spread_with_label hb i hs k Set.univ
  rw [Set.univ_inter,measure_univ,mul_one] at h
  rw [Measure.real,h]
  split <;> simp

end
end FirstBatch.IV.Poisson.Marked
