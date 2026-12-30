import FirstBatch.V.TestingRisk
import FirstBatch.V.Identification

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open scoped Classical
def common (w v : Path) := ∀ i, (v i).1.1 = (w i).1.1 ∧ (v i).2 = (w i).2
abbrev time (w : Path) (i : ℕ) := (w i).1.1

/-- An oracle purchase protocol can inspect all costs and random seeds in
advance. All it must pay for is the set of distinct revealed values.
Changing the unseen values cannot change the transcript. -/
structure Purchase (D : Cap) (f : Path → ℝ) where
  measurable : Measurable f
  seen : Path → Set ℕ
  inspect : ∀ i, MeasurableSet {w | i ∈ seen w}
  legal : ∀ w, ∀ i ∈ seen w, visible D (time w i)
  stable : ∀ w v, common w v → (∀ i ∈ seen w, v i = w i) →
    seen v = seen w ∧ f v = f w

variable {D : Cap} {f : Path → ℝ}

abbrev dataLaw (P : Measure Case) [IsProbabilityMeasure P] := iid (experiment P)

def UniformHP (F : Measure ℕ) (f : Path → ℝ) (r δ : ℝ) :=
  ∀ (P : Measure Case) [IsProbabilityMeasure P], marginal P = F →
    Accurate (dataLaw P) (target P) r δ f

def UniformRMS (F : Measure ℕ) (f : Path → ℝ) (r : ℝ) :=
  ∀ (P : Measure Case) [IsProbabilityMeasure P], marginal P = F →
    Quadratic (dataLaw P) (target P) r f

namespace Purchase
variable (p : Purchase D f)

def fee (n : ℕ) (w : Path) : ℝ :=
  ∑ i ∈ (range n).filter (fun i => i ∈ p.seen w), (time w i:ℝ)

/-- Absolute continuity of the information argument only needs the budget
under the plus population. Arbitrarily large finite costs on rare paths
are allowed. -/
def Expected (P : Measure Case) [IsProbabilityMeasure P] (B : ℝ) :=
  ∃ T : Path → ℝ, Integrable T (dataLaw P) ∧ (∫ w, T w ∂dataLaw P) ≤ B ∧
    ∀ᵐ w ∂dataLaw P, (p.seen w).Finite ∧ ∀ n, p.fee n w ≤ T w

def Works (F : Measure ℕ) (B : ℝ) :=
  ∀ (P : Measure Case) [IsProbabilityMeasure P], marginal P = F → p.Expected P B

def Bounded (B : ℝ) := ∀ w, (p.seen w).Finite ∧ ∀ n, p.fee n w ≤ B

theorem expected_of_bound {B : ℝ} (h : p.Bounded B)
    (P : Measure Case) [IsProbabilityMeasure P] : p.Expected P B :=
  ⟨fun _ => B,integrable_const _,by simp,Eventually.of_forall h⟩

theorem works_of_bound {B : ℝ} (F : Measure ℕ) (h : p.Bounded B) : p.Works F B :=
  fun P _ _ => p.expected_of_bound h P

include p in
/-- Coupling by the very same seed sequence applies to randomized policies. -/
theorem tail_blind (w : Path) (y : unitInterval) :
    f (stream (Prod.map (replaceTail D y) id) w) = f w := by
  refine (p.stable w (stream (Prod.map (replaceTail D y) id) w) (fun i => ⟨time_replace D y _,rfl⟩) ?_).2
  intro i hi
  have g : visible D (w i).1.1 := p.legal w i hi
  simp only [stream,Prod.map,replaceTail,if_pos g,id]

theorem tail_law (D : Cap) (P : Measure Case) [IsProbabilityMeasure P] (y : unitInterval) :
    MeasurePreserving (stream (Prod.map (replaceTail D y) id))
      (dataLaw P) (dataLaw (completion D y P)) :=
  stream_law ((completion_law D y P).prod (MeasurePreserving.id _))

end Purchase

end
end FirstBatch.V
