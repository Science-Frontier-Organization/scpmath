import FirstBatch.IV.WindowRemoval

/-! # Uniform Lᵖ estimates independent of the realization of either process -/

open MeasureTheory
open scoped Classical ENNReal

namespace FirstBatch.IV.Boxes
noncomputable section
open Poisson Windows ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → Cloud}
    {b n k : ℕ} {p C D : ℝ} {X Y : Ω → ℝ}

def Controlled (P : Measure Ω) (p : ℝ) (n : ℕ) (X : Ω → ℝ) (C : ℝ) :=
  0 ≤ C ∧ MemLp X (ENNReal.ofReal p) P ∧
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * ell n ^ 5)

lemma Controlled.add (h : Controlled P p n X C) (h' : Controlled P p n Y D) (hp : 1 ≤ p) :
    Controlled P p n (X+Y) (C+D) := by
  have hn : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  refine ⟨add_nonneg h.1 h'.1,h.2.1.add h'.2.1,?_⟩
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg h.1 (pow_nonneg (ell_pos _).le _))
    (mul_nonneg h'.1 (pow_nonneg (ell_pos _).le _))]
  exact (eLpNorm_add_le h.2.1.aestronglyMeasurable h'.2.1.aestronglyMeasurable hn).trans
    (add_le_add h.2.2 h'.2.2)

lemma Controlled.four (h : Controlled P p n X C) (hp : 1 ≤ p) :
    Controlled P p n (fun ω => 4 * X ω) (4*C) := by
  have he : (fun ω => 4 * X ω) = (X+X)+(X+X) := by
    ext ω
    simp only [Pi.add_apply]
    ring
  rw [he,show 4*C = C+C+(C+C) by ring]
  exact (h.add h hp).add (h.add h hp) hp

lemma Controlled.mono (h : Controlled P p n X C) (hm : AEMeasurable Y P)
    (he : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ X ω) : Controlled P p n Y C := by
  refine ⟨h.1,h.2.1.mono' hm.aestronglyMeasurable he,(eLpNorm_mono_ae ?_).trans h.2.2⟩
  filter_upwards [he] with ω hω
  exact hω.trans (le_abs_self _)

def attach (X : Ω → Sample b) (ω : Ω) := (X ω,ω)

lemma attach_preserving {X : Ω → Sample b}
    (hx : MeasurePreserving X P (pointerLaw b)) :
    MeasurePreserving (attach X) P (P.map (attach X)) :=
  ⟨hx.measurable.prodMk measurable_id,rfl⟩

lemma attach_exact [IsProbabilityMeasure P] {X : Ω → Sample b}
    (hx : MeasurePreserving X P (pointerLaw b)) :
    ExactCoupling b P (P.map (attach X)) := by
  have hm := (attach_preserving hx).measurable
  refine ⟨isProbabilityMeasure_map hm.aemeasurable,
    ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩⟩
  · rw [Measure.map_map measurable_fst hm]
    exact hx.map_eq
  · rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id

theorem charge_uniform (hb : 0 < b) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (A : ℕ → Ω → Cloud) (X : Ω → Sample b) (n : ℕ), Process P A volume →
      MeasurePreserving X P (pointerLaw b) →
      Controlled P p n (charge hb A n (Windows.radius n) ∘ attach X) C := by
  let k := ⌈p⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
  obtain ⟨C,hC,hc⟩ := rapid_upper hb hk 0
  let D := C^((k:ℝ)⁻¹)
  have hD : 0 ≤ D := Real.rpow_nonneg hC _
  refine ⟨D,hD,fun P _ A X n h hx => ?_⟩
  have hT := attach_exact hx
  letI := hT.1
  have hu := charge_moment h hT hb n (Windows.radius n) hk
  have hv := hu.2.trans (hc n)
  simp only [pow_zero,inv_one] at hv
  have he := real_lp_of_nat (charge_measurable h hb n _).aemeasurable
    (charge_nonneg _ _ _ _) hp (Nat.le_ceil p) zero_le_one hC hu.1 hv
  have hf := attach_preserving hx
  refine ⟨hD,he.1.comp_measurePreserving hf,?_⟩
  rw [eLpNorm_comp_measurePreserving he.1.aestronglyMeasurable hf]
  exact he.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (ell_ge _)) hD))

theorem diag_uniform (hb : 0 < b) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (A : ℕ → Ω → Cloud) (n : ℕ), Process P A volume →
      Controlled P p n (Windows.diagCost A b n) C := by
  let k := ⌈p⌉₊
  obtain ⟨C,hC,hc⟩ := ((diag_upper hb).pow k).left (PPP.momentConst_nonneg k)
  let D := C^((k:ℝ)⁻¹)
  have hD : 0 ≤ D := Real.rpow_nonneg hC _
  refine ⟨D,hD,fun P _ A n h => ?_⟩
  have hi := count_moment h (diag_measurable b n) (diag_valid b n) k
  have hu := hi.2.trans (hc n).2
  rw [one_mul] at hu
  have he := real_lp_of_nat (diagCost_measurable h b n).aemeasurable (diag_nonneg _ _ _)
    hp (Nat.le_ceil p) (ell_pos n).le hC hi.1 hu
  exact ⟨hD,he.1,he.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (ell_ge _) (by decide)) hD))⟩

end
end FirstBatch.IV.Boxes
