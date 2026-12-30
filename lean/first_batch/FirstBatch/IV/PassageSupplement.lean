import FirstBatch.IV.PassageCovariance
import FirstBatch.IV.PassageRates
import FirstBatch.IV.LayerCake
import FirstBatch.IV.UniformMoments
import FirstBatch.IV.Conclusions

/-! # Sections 7.4–7.5 with the exact range a ≥ 2

Combine the piecewise bounds of (7.28)–(7.30) with (A.7).
The bound is for the unscaled variable Zₐ of (7.22) itself.
-/

open MeasureTheory
namespace FirstBatch.IV
noncomputable section

variable {b : ℕ} {μ σ a : ℝ} (hb : 0 < b)

namespace Passage

theorem measurable_Z (a μ : ℝ) :
    Measurable (fun ω : Sample b => passageFluct (history ω) hb μ a) :=
  (measurable_of_countable (fun n : ℕ => ((n:ℝ)-a^2)/(a*Real.sqrt a))).comp
    (measurable_passage hb (μ*a))

theorem bounds_of_q (hμ : 0 < μ) (hσ : 0 < σ) (h : LogMomentBounds b μ σ)
    {p : ℝ} (hp : 0 < p) {q : ℕ} (hq : 2*p < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a ≥ 2,
      Integrable (fun ω : Sample b => |passageFluct (history ω) hb μ a|^p) (pointerLaw b) ∧
      (∫ ω : Sample b, |passageFluct (history ω) hb μ a|^p ∂pointerLaw b) ≤ K := by
  obtain ⟨C,hC,hs⟩ := equation728 hb hμ hσ h q
  have hq' : p < (q:ℝ)/2 := by linarith
  have h₀ := sub_pos.mpr hq'
  refine ⟨1+p*(2*C)/((q:ℝ)/2-p),by positivity,fun a ha => ?_⟩
  have hZ : Measurable (fun ω : Sample b => |passageFluct (history ω) hb μ a|) :=
    (measurable_Z hb a μ).abs
  have h₁ := equationA7 (P := pointerLaw b) (ae_of_all _ fun _ => abs_nonneg _)
    hZ.aemeasurable hp hq' (C := 2*C) (fun _ hx => (hs a ha _ hx).2.2.2)
  exact ⟨h₁.1,h₁.2.2.2⟩

theorem uniform (hμ : 0 < μ) (hσ : 0 < σ) (h : LogMomentBounds b μ σ) :
    UniformMoments (pointerLaw b) (fun (a : Set.Ici (2:ℝ)) ω =>
      passageFluct (history ω) hb μ a.val) := by
  refine ⟨fun a => measurable_Z hb a.val μ,fun k => ?_⟩
  rcases k.eq_zero_or_pos with rfl|hk
  · exact ⟨1,zero_le_one,fun _ => by simp⟩
  obtain ⟨q,hq⟩ := exists_nat_gt (2*(k:ℝ))
  obtain ⟨K,hK,hs⟩ := bounds_of_q hb hμ hσ h (Nat.cast_pos.mpr hk) hq
  refine ⟨K,hK,fun a => ?_⟩
  simpa only [Real.rpow_natCast] using hs a.val a.property

/-- The precise moment range of (7.31), followed by uniform integrability. -/
theorem equation731 (hμ : 0 < μ) (hσ : 0 < σ) (h : LogMomentBounds b μ σ)
    {r : ℝ} (hr : 1 ≤ r) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ a ≥ 2,
      Integrable (fun ω : Sample b => |passageFluct (history ω) hb μ a|^(r+1)) (pointerLaw b) ∧
      (∫ ω : Sample b, |passageFluct (history ω) hb μ a|^(r+1) ∂pointerLaw b) ≤ K) ∧
    UniformIntegrable (fun (a : Set.Ici (2:ℝ)) (ω : Sample b) =>
      |passageFluct (history ω) hb μ a.val|^r) 1 (pointerLaw b) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2*(r+1))
  exact ⟨bounds_of_q hb hμ hσ h (by linarith) hq,(uniform hb hμ hσ h).real_ui (by linarith)⟩

end Passage

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {B : Ω → Trajectory} {hB : StandardBrownian Q B 1}

/-- Theorem 1.1 already supplies every hypothesis for the two additional
claims in §7. The covariance uses the same normalized Brownian motion as
the limit in PassageLaw. -/
theorem ForwardLaw.passage_supplement (h : ForwardLaw b μ σ hB) :
    UniformMoments (pointerLaw b) (fun (a : Set.Ici (2:ℝ)) ω =>
      passageFluct (history ω) hb μ a.val) ∧
    ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      Poisson.cov Q (fun ω => inverseLimit (doubleLimit (B ω)) u)
        (fun ω => inverseLimit (doubleLimit (B ω)) v) = u*v*min u v := by
  refine ⟨Passage.uniform hb h.drift_pos h.scale_pos (log_bounds_of_convergence h.moments),
    fun _ hu _ hv => (h.passage hb).brownian.equation735 hu hv⟩

end
end FirstBatch.IV
