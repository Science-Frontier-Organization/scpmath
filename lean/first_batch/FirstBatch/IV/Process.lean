import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A point process on the upper quadrant

An outcome gives a finite cloud on each bounded triangle. Consistency
identifies these clouds as restrictions of one locally finite configuration.
We use the characterization of a simple Poisson process by its avoidance
probabilities. The intensity measure is restricted to a triangle only when
evaluating these probabilities.
-/

open MeasureTheory
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Cloud := Finset Plane

def triangle (N : ℕ) : Set Plane := {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < N}

def separated (S : Cloud) := ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

def clearAt (S : Cloud) (u : ℝ) := ∀ p ∈ S, p.1 ≠ u ∧ p.2 ≠ u

def avoids (S : Cloud) (D : Set Plane) := ∀ p ∈ S, p ∉ D

def Intensity (ρ : Measure Plane) : Prop := volume ≤ ρ ∧ ρ ≤ 2 • volume

structure Process {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Ω → Cloud) (ρ : Measure Plane) : Prop where
  valid : ∀ᵐ ω ∂P, ∀ N, ∀ p ∈ A N ω, p ∈ triangle N
  consistent : ∀ᵐ ω ∂P, ∀ n N, n ≤ N →
    A n ω = (A N ω).filter (fun p => p.2 < (n:ℝ))
  distinct : ∀ᵐ ω ∂P, ∀ N, separated (A N ω)
  clear : ∀ u : ℝ, ∀ᵐ ω ∂P, ∀ N, clearAt (A N ω) u
  measurable : ∀ (N : ℕ) (D : Set Plane), MeasurableSet D → D ⊆ triangle N →
    MeasurableSet {ω | avoids (A N ω) D}
  void : ∀ (N : ℕ) (D : Set Plane), MeasurableSet D → D ⊆ triangle N →
    P {ω | avoids (A N ω) D} = ENNReal.ofReal (Real.exp (-(ρ D).toReal))

end
end FirstBatch.IV.Poisson
