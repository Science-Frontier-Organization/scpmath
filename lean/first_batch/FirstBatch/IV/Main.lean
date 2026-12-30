import FirstBatch.IV.Conclusions
import FirstBatch.IV.Forward
import FirstBatch.IV.Wiener

/-! # The functional logarithmic limit and the first-passage law

These results quantify the constants outside the number of pointers.
The universal rates are obtained from occupied meshes. The identifications
with the mean and variance rates of the continuous model are separate.
-/

open MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {b : ℕ} {μ v : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {B : Ω → Trajectory}

/-- Theorem 1.1 with any standard Brownian motion as the target. -/
theorem Grid.Absolute.forward (h : Grid.Absolute μ v) (hb : 0 < b)
    (hB : StandardBrownian Q B 1) : ForwardLaw b (drift b μ) (volatility b v) hB :=
  forward_of_uniform hb h hB (main_uniform hb h hB)

/-- Theorem 1.2 derived on the same space with the same constants. -/
theorem Grid.Absolute.passage (h : Grid.Absolute μ v) (hb : 0 < b)
    (hB : StandardBrownian Q B 1) :
    PassageLaw hb (drift b μ) (volatility b v) Q (fun ω => doubleLimit (B ω)) :=
  (h.forward hb hB).passage hb

/-- Theorem 1.1, with a concrete Brownian motion and all constants independent of b. -/
theorem theorem_1_1 :
    ∃ μ v : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < v ∧ Grid.Absolute μ v ∧
      ∀ b : ℕ, 0 < b →
        drift b μ = 2 * μ * Real.sqrt b ∧ (volatility b v)^2 = 2 * v * Real.sqrt b ∧
        ForwardLaw b (drift b μ) (volatility b v) Wiener.standard := by
  obtain ⟨μ,v,h,_⟩ := Grid.absolute_rates
  exact ⟨μ,v,h.strict.1,h.strict.2.1,h.strict.2.2,h,fun b hb =>
    ⟨drift_eq b μ,volatility_sq b h.strict.2.2.le,h.forward hb Wiener.standard⟩⟩

/-- Joint assertion of Theorems 1.1 and 1.2 without an input process limit. -/
theorem theorems_1_1_and_1_2 :
    ∃ μ v : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < v ∧ Grid.Absolute μ v ∧
      ∀ b : ℕ, ∀ hb : 0 < b,
        ForwardLaw b (drift b μ) (volatility b v) Wiener.standard ∧
        PassageLaw hb (drift b μ) (volatility b v) Wiener.law
          (fun ω => doubleLimit (Wiener.path ω)) := by
  obtain ⟨μ,v,h₁,h₂,h₃,h,H⟩ := theorem_1_1
  exact ⟨μ,v,h₁,h₂,h₃,h,fun b hb => ⟨(H b hb).2.2,h.passage hb Wiener.standard⟩⟩

/-- Equation (1.7), with the literal scalar normalization. -/
theorem Grid.Absolute.bonner (h : Grid.Absolute μ v) :
    NormalLimit (pointerLaw 1) (fun n ω =>
      (Real.log (adder (history ω) n) - 2*μ*Real.sqrt n) /
        (Real.sqrt (2*v) * fourthRoot n)) := by
  have hu := (h.forward (by decide : 0 < 1) Wiener.standard).marginal
  simpa only [mainPath_one,L,drift_eq,Nat.cast_one,Real.sqrt_one,mul_one,
    volatility,speed,mul_comm v (2:ℝ)] using hu

/-- The positive-constant assertion of Bonner's distributional conjecture. -/
theorem bonner_conjecture :
    ∃ a σ : ℝ, 0 < a ∧ 0 < σ ∧ NormalLimit (pointerLaw 1) (fun n ω =>
      (Real.log (adder (history ω) n) - a*Real.sqrt n) / (σ * fourthRoot n)) := by
  obtain ⟨μ,v,hμ,_,hv,h,_⟩ := theorem_1_1
  exact ⟨2*μ,Real.sqrt (2*v),by positivity,by positivity,h.bonner⟩

end
end FirstBatch.IV
