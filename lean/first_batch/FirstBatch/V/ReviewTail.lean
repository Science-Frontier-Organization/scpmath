import FirstBatch.V.Heavy

/-! # Equation (2.8) with the cost tail including infinite waiting times -/

namespace FirstBatch.V
open MeasureTheory Real Filter Asymptotics Topology
open scoped ENNReal
noncomputable section

/-- The code t=0 exceeds every finite waiting threshold. -/
def costTail (F : Measure ℕ) (x : ℝ) := F.real {t | t = 0 ∨ x < (t:ℝ)}
def rootTail (F : Measure ℕ) (x : ℝ) := F.real {t | t = 0 ∨ x < rootTime t}
def ReciprocalCostTail (F : Measure ℕ) := ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
  ∀ᶠ n : ℕ in atTop, a/n ≤ costTail F n ∧ costTail F n ≤ b/n

def extendedTime (t : ℕ) : ℝ≥0∞ := if t = 0 then ⊤ else t
def extendedRootTime (t : ℕ) : ℝ≥0∞ := if t = 0 then ⊤ else ENNReal.ofReal (rootTime t)

variable {F : Measure ℕ} [IsProbabilityMeasure F]

theorem finite_of_cost_tail (h : ReciprocalCostTail F) : finiteTimes F := by
  obtain ⟨_,b,_,_,ha⟩ := h
  have hb : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₀ : F.real {0} ≤ 0 := by
    apply ge_of_tendsto hb
    filter_upwards [ha] with n hn
    exact le_trans (measureReal_mono (fun _ h => Or.inl h)) hn.2
  have he := ofReal_measureReal (μ := F) (s := {0})
  rw [ENNReal.ofReal_eq_zero.mpr h₀] at he
  rw [finiteTimes,ae_iff]
  simpa using he.symm

omit [IsProbabilityMeasure F] in
lemma tail_no_atom (h : finiteTimes F) (p : ℕ → Prop) :
    F.real {t | t = 0 ∨ p t} = F.real {t | p t} := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h] with t ht
  change (t = 0 ∨ p t) = p t
  simp [ht]

omit [IsProbabilityMeasure F] in
lemma tail_at_nat (h : finiteTimes F) (n : ℕ) : costTail F n = F.real {t | n < t} := by
  rw [costTail,tail_no_atom h]
  simp

theorem reciprocal_cost_tail_iff :
    ReciprocalCostTail F ↔ finiteTimes F ∧ ReciprocalTail F := by
  constructor
  · intro h
    have hf := finite_of_cost_tail h
    obtain ⟨a,b,ha,hb,he⟩ := h
    refine ⟨hf,a,b,ha,hb,?_⟩
    simpa only [tail_at_nat hf] using he
  · rintro ⟨hf,a,b,ha,hb,he⟩
    refine ⟨a,b,ha,hb,?_⟩
    simpa only [tail_at_nat hf] using he

theorem heavy_cost_tail : ReciprocalCostTail heavyLaw :=
  reciprocal_cost_tail_iff.mpr ⟨heavy_fin,heavy_power⟩

theorem eq28_extended (h : ReciprocalCostTail F) :
    finiteTimes F ∧ (∫⁻ t, extendedTime t ∂F) = ⊤ ∧
    (∫⁻ t, extendedRootTime t ∂F) < ⊤ ∧
    (∫ t, rootTime t ∂F) = (∫ x in Set.Ioi 0, rootTail F x) ∧
    (∫ t, rootTime t ∂F) = (∫ x : ℝ in Set.Ioi 0, costTail F (x^2)) ∧
    noCapRisk F =O[atTop] (fun n : ℕ => 1/√(n:ℝ)) := by
  obtain ⟨hf,ht⟩ := reciprocal_cost_tail_iff.mp h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := eq28 F ht
  refine ⟨hf,?_,?_,?_,?_,(eq27 hf).mpr h₂⟩
  · have he : extendedTime =ᵐ[F] fun t => ENNReal.ofReal (t:ℝ) := by
      filter_upwards [hf] with t h
      simp [extendedTime,h]
    rw [lintegral_congr_ae he]
    exact eq_top_iff.mpr (le_of_not_gt fun hh => h₁
      ⟨(measurable_of_countable _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => Nat.cast_nonneg t)).mpr hh⟩)
  · have he : extendedRootTime =ᵐ[F] fun t => ENNReal.ofReal (rootTime t) := by
      filter_upwards [hf] with t h
      simp [extendedRootTime,h]
    rw [lintegral_congr_ae he]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all F fun t => sqrt_nonneg (t:ℝ))).mp h₂.2
  · simpa only [rootTail,tail_no_atom hf] using h₃
  · simpa only [costTail,tail_no_atom hf] using h₄

end
end FirstBatch.V
