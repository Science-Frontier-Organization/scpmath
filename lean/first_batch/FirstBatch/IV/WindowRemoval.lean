import FirstBatch.IV.WindowDecay
import FirstBatch.IV.DiagonalCharge

/-! # Lemma 5.2. The original cutoff, all prefixes, and all choices of deletions -/

open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Ω → Cloud} {b : ℕ}
    {P : Measure Ω} {T : ℕ → Measure (Sample b × Ω)}

/-- The event controls the cost for the actual number deleted. A common
majorant works even on the exceptional set. The diagonal bound applies
to an arbitrary subconfiguration left by previous deletions. -/
theorem removal (p : Process P A volume) (hb : 0 < b)
    (hT : ∀ n, ExactCoupling b P (T n)) (n : ℕ) (R : ℝ) :
    ∀ᵐ z ∂T n, ∀ m ≤ n, ∀ D ⊆ slots b m, (∀ s ∈ D, discLong z.1 R s) →
    ∀ E ⊆ cloudPrefix A b m z.2, (∀ x ∈ E, cloudLong b R x) →
    let total := loss (sep (pointerArc (history z.1))) (slots b m) D +
      loss pairwiseFit (cloudPrefix A b m z.2) E
    (z ∈ good hb A n R → total ≤ ((D.card:ℝ)+E.card) * (1/2:ℝ)^(R/(16*height b))) ∧
    total ≤ charge hb A n R z ∧
    ∀ G ⊆ cloudPrefix A b m z.2 \ E, (∀ x ∈ G, diagonal b x) →
      loss pairwiseFit (cloudPrefix A b m z.2 \ E) G ≤ diagCost A b n z.2 := by
  filter_upwards [(hT n).2.2.quasiMeasurePreserving.ae p.consistent] with z hc
  intro m hm D hd hL E he hM
  refine ⟨fun hg => ?_,all_deletions hb hc hm hd hL he hM,
    fun G hg hx => diagonal_loss hc hb hm sdiff_subset hg hx⟩
  have hu := combined_loss hb hc hm hd hL he hM
  rw [weight,if_pos hg] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (witness_rate hb hg.1) (by positivity))

theorem lemma52 [IsProbabilityMeasure P] (h : Process P A volume) (hb : 0 < b)
    (hT : ∀ n, ExactCoupling b P (T n)) {p : ℝ} (hp : 1 ≤ p) :
    (∀ n, 0 < n → (T n).real (good hb A n (radius n))ᶜ ≤
      4*(n:ℝ)^2*Real.exp (-(radius n / (32*height b)))) ∧
    (∀ n, MemLp (charge hb A n (radius n)) (ENNReal.ofReal p) (T n)) ∧
    (∀ K : ℝ, Tendsto (fun n : ℕ => (n:ℝ)^K *
      (eLpNorm (charge hb A n (radius n)) (ENNReal.ofReal p) (T n)).toReal)
      atTop (𝓝 0)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, MemLp (diagCost A b n) (ENNReal.ofReal p) P ∧
      eLpNorm (diagCost A b n) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * (1+Real.log (n+2))) := by
  obtain ⟨_,_,hc⟩ := charge_lp h hb hp 0
  exact ⟨fun n hn => equation55 h (hT n) hb hn _,fun n => (hc n _ (hT n)).1,
    charge_decay h hb hp hT,diag_lp h hb hp⟩

end
end FirstBatch.IV.Windows
