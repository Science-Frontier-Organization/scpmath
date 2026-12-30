import FirstBatch.IV.Main

/-! # Uniqueness of the constants following (1.7)

The competing normalization is only assumed to converge weakly. We
compare open and closed half-lines directly, so the competing sequence
does not need any extra moment or uniform integrability hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace FirstBatch.IV
noncomputable section

namespace NormalLimit

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {X Y L : ℕ → Γ → ℝ} {x y μ ν σ τ : ℝ}

lemma compare (h : NormalLimit P X) (g : NormalLimit P Y)
    (e : ∀ᶠ n in atTop, ∀ ω, x < X n ω → y ≤ Y n ω) : y ≤ x := by
  obtain ⟨hx,h⟩ := h
  obtain ⟨hy,g⟩ := g
  have a := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (isOpen_Ioi (a := x))
  have b := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto g (isClosed_Ici (a := y))
  have c : ∀ᶠ n in atTop, P.map (X n) (Set.Ioi x) ≤ P.map (Y n) (Set.Ici y) := by
    filter_upwards [e] with n hn
    rw [Measure.map_apply (hx n) measurableSet_Ioi,Measure.map_apply (hy n) measurableSet_Ici]
    exact measure_mono fun ω hω => hn ω hω
  have le : gaussianReal 0 1 (Set.Ioi x) ≤ gaussianReal 0 1 (Set.Ici y) :=
    a.trans ((liminf_le_liminf c).trans (le_trans liminf_le_limsup b))
  refine le_of_not_gt fun hxy => ?_
  have ne : gaussianReal 0 1 (Set.Ioo x y) ≠ 0 := by
    intro hz
    have hh := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
    rw [Real.volume_Ioo] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' hh
  have hd : Disjoint (Set.Ici y) (Set.Ioo x y) :=
    Set.disjoint_left.mpr fun _ hi hj => not_le.mpr hj.2 hi
  have sub : Set.Ici y ∪ Set.Ioo x y ⊆ Set.Ioi x := by
    rintro t (ht|ht)
    · exact hxy.trans_le ht
    · exact ht.1
  exact (not_le.mpr (ENNReal.lt_add_right (measure_ne_top (gaussianReal 0 1) (Set.Ici y)) ne))
    (by rw [← measure_union hd measurableSet_Ioo]; exact (measure_mono sub).trans le)

lemma threshold (hσ : 0 < σ) (hτ : 0 < τ)
    (h : NormalLimit P (fun n ω => (L n ω - μ * Real.sqrt n) / (σ * fourthRoot n)))
    (g : NormalLimit P (fun n ω => (L n ω - ν * Real.sqrt n) / (τ * fourthRoot n)))
    (e : ∀ᶠ n : ℕ in atTop, y * τ ≤ x * σ + (μ - ν) * fourthRoot n) : y ≤ x := by
  apply h.compare g
  filter_upwards [e,eventually_gt_atTop 0] with n hn hn'
  intro ω hω
  have hr := fourthRoot_pos (Nat.cast_pos.mpr hn')
  have he := mul_le_mul_of_nonneg_right hn hr.le
  rw [add_mul,mul_assoc (μ-ν),← sq,fourthRoot_sq (Nat.cast_nonneg n)] at he
  rw [lt_div_iff₀ (mul_pos hσ hr)] at hω
  rw [le_div_iff₀ (mul_pos hτ hr)]
  linarith

lemma drift_le (hσ : 0 < σ) (hτ : 0 < τ)
    (h : NormalLimit P (fun n ω => (L n ω - μ * Real.sqrt n) / (σ * fourthRoot n)))
    (g : NormalLimit P (fun n ω => (L n ω - ν * Real.sqrt n) / (τ * fourthRoot n))) :
    μ ≤ ν := by
  by_contra! lt
  have ht : Tendsto (fun n : ℕ => (μ - ν) * fourthRoot n) atTop atTop :=
    (fourthRoot_tendsto.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr lt)
  apply not_le.mpr (zero_lt_one : (0:ℝ) < 1)
  apply threshold (x := 0) (y := 1) hσ hτ h g
  simpa only [one_mul,zero_mul,zero_add] using ht.eventually (eventually_ge_atTop τ)

lemma scale_le (hσ : 0 < σ) (hτ : 0 < τ)
    (h : NormalLimit P (fun n ω => (L n ω - μ * Real.sqrt n) / (σ * fourthRoot n)))
    (g : NormalLimit P (fun n ω => (L n ω - μ * Real.sqrt n) / (τ * fourthRoot n))) :
    σ ≤ τ := by
  apply (div_le_one hτ).mp
  apply threshold (x := 1) (y := σ/τ) hσ hτ h g
  exact Eventually.of_forall fun n => by simp [div_mul_cancel₀ _ hτ.ne']

theorem normalization_unique (hσ : 0 < σ) (hτ : 0 < τ)
    (h : NormalLimit P (fun n ω => (L n ω - μ * Real.sqrt n) / (σ * fourthRoot n)))
    (g : NormalLimit P (fun n ω => (L n ω - ν * Real.sqrt n) / (τ * fourthRoot n))) :
    μ = ν ∧ σ = τ := by
  have he := le_antisymm (drift_le hσ hτ h g) (drift_le hτ hσ g h)
  subst ν
  exact ⟨rfl,le_antisymm (scale_le hσ hτ h g) (scale_le hτ hσ g h)⟩

end NormalLimit

theorem Grid.Absolute.bonner_unique {a v μ σ : ℝ} (h : Grid.Absolute a v)
    (hσ : 0 < σ) (g : NormalLimit (pointerLaw 1) (fun n ω =>
      (Real.log (adder (history ω) n) - μ*Real.sqrt n) / (σ * fourthRoot n))) :
    μ = 2*a ∧ σ = Real.sqrt (2*v) := by
  have hv := h.strict.2.2
  exact NormalLimit.normalization_unique
    (L := fun n ω => Real.log (adder (history ω) n)) hσ (by positivity : 0 < Real.sqrt (2*v))
    g h.bonner

#print axioms NormalLimit.normalization_unique
#print axioms Grid.Absolute.bonner_unique

end
end FirstBatch.IV
