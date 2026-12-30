import FirstBatch.IV.UniformMoments

/-! # Appendix A.7 for the pointer law and the first strict passage process -/

open MeasureTheory Filter
open scoped ENNReal

namespace FirstBatch.IV

noncomputable section

variable {b : ℕ} {μ σ v : ℝ}

theorem LogMomentBounds.uniform (h : LogMomentBounds b μ σ) :
    UniformMoments (pointerLaw b)
      (fun n ω => mainPath (history ω) μ σ n 1) := by
  refine ⟨fun n => measurable_main_one b n μ σ,fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := h k
  refine ⟨C+1,by positivity,fun n =>
    ⟨mainPath_integrable b n μ σ (fun x => |x|^k),?_⟩⟩
  rcases n.eq_zero_or_pos with rfl|hn
  · cases k with
    | zero => simpa using hC
    | succ k => simpa [mainPath_one,L] using show 0 ≤ C+1 by positivity
  · exact (hb n hn).trans (le_add_of_nonneg_right zero_le_one)

theorem LogMomentBounds.passage_uniform (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (h : LogMomentBounds b μ σ) :
    UniformMoments (pointerLaw b)
      (fun (a : Set.Ici (4:ℝ)) ω => arrival (history ω) hb μ σ a.val 1) := by
  refine ⟨fun a => measurable_arrival_one hb a.val μ σ,fun k => ?_⟩
  obtain ⟨C,hC,hb'⟩ := arrival_moments hb hμ hσ h k
  refine ⟨C,hC,fun a => ⟨?_,hb' a.val a.property⟩⟩
  simp only [arrival,mul_one,one_pow]
  exact passage_integrable hb (μ*a.val) fun n =>
    |μ * ((n:ℝ)-a.val^2)/(2*σ*a.val*Real.sqrt a.val)|^k

/-- (A.10) for every real order in the paper and uniform integrability
of each power, under the original (infinite) pointer product measure. -/
theorem Grid.Absolute.equationA10 (h : Grid.Absolute μ v) (hb : 0 < b) {p : ℝ} (hp : 1 ≤ p) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun ω : Sample b =>
        |mainPath (history ω) (drift b μ) (volatility b v) n 1|^(2*p)) (pointerLaw b) ∧
      (∫ ω : Sample b, |mainPath (history ω) (drift b μ) (volatility b v) n 1|^(2*p)
        ∂pointerLaw b) ≤ C) ∧
    UniformIntegrable (fun n (ω : Sample b) =>
      |mainPath (history ω) (drift b μ) (volatility b v) n 1|^(2*p)) 1 (pointerLaw b) := by
  have hx := (ClockGrid.log_bounds hb h).uniform
  have hp' : 0 ≤ 2*p := by linarith
  exact ⟨hx.real_bound hp',hx.real_ui hp'⟩

theorem Grid.Absolute.both_uniform (h : Grid.Absolute μ v) (hb : 0 < b) {p : ℝ} (hp : 0 ≤ p) :
    UniformIntegrable (fun n (ω : Sample b) =>
      |mainPath (history ω) (drift b μ) (volatility b v) n 1|^p) 1 (pointerLaw b) ∧
    UniformIntegrable (fun (a : Set.Ici (4:ℝ)) (ω : Sample b) =>
      |arrival (history ω) hb (drift b μ) (volatility b v) a.val 1|^p) 1 (pointerLaw b) := by
  have hx := ClockGrid.log_bounds hb h
  exact ⟨hx.uniform.real_ui hp,
    (hx.passage_uniform hb (drift_pos hb h.strict.1) (volatility_pos hb h.strict.2.2)).real_ui hp⟩

end
end FirstBatch.IV
