import FirstBatch.IV.PPPShell
import FirstBatch.IV.PPPProduct
import Mathlib.Probability.Distributions.Poisson

/-! # The common sampling space for every window

For each layer sample an independent Poisson number of points and an
independent stream of positions distributed according to normalized
intensity. Only the initial segment of the stream is retained. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

abbrev Row := ℕ × (ℕ → Plane)
abbrev Sample := ℕ → Row
abbrev Index := ℕ × ℕ

def mark (i : Index) (ω : Sample) := (ω i.1).2 i.2

def separate (p q : Plane) :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

variable (S : Source)

def stream (n : ℕ) : Measure (ℕ → Plane) :=
  Measure.infinitePi fun _ : ℕ => location S n

instance stream_prob (n : ℕ) : IsProbabilityMeasure (stream S n) := by unfold stream; infer_instance

def rowLaw (n : ℕ) : Measure Row := (poissonMeasure (rate S n)).prod (stream S n)

instance row_prob (n : ℕ) : IsProbabilityMeasure (rowLaw S n) := by unfold rowLaw; infer_instance

def sampleLaw : Measure Sample := Measure.infinitePi (rowLaw S)

instance sample_prob : IsProbabilityMeasure (sampleLaw S) := by unfold sampleLaw; infer_instance

lemma stream_projection (n : ℕ) : MeasurePreserving Prod.snd (rowLaw S n) (stream S n) :=
  ⟨measurable_snd,by rw [rowLaw,Measure.map_snd_prod,measure_univ,one_smul]⟩

lemma row_mark (n k : ℕ) :
    MeasurePreserving (fun r : Row => r.2 k) (rowLaw S n) (location S n) :=
  (projection (fun _ : ℕ => location S n) k).comp (stream_projection S n)

lemma mark_projection (i : Index) :
    MeasurePreserving (mark i) (sampleLaw S) (location S i.1) :=
  (row_mark S i.1 i.2).comp (projection (rowLaw S) i.1)

lemma mark_pair {i j : Index} (hij : i ≠ j) :
    MeasurePreserving (fun ω => (mark i ω,mark j ω)) (sampleLaw S)
      ((location S i.1).prod (location S j.1)) := by
  rcases i with ⟨n,k⟩
  rcases j with ⟨m,l⟩
  by_cases h : n = m
  · subst m
    have hkl : k ≠ l := fun he => hij (by rw [he])
    exact ((projection_pair (fun _ : ℕ => location S n) hkl).comp
      (stream_projection S n)).comp (projection (rowLaw S) n)
  · exact ((row_mark S n k).prod (row_mark S m l)).comp (projection_pair (rowLaw S) h)

lemma separate_measurable : MeasurableSet {x : Plane × Plane | separate x.1 x.2} :=
  (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).compl.inter
    ((measurableSet_eq_fun measurable_fst.fst measurable_snd.snd).compl.inter
      ((measurableSet_eq_fun measurable_fst.snd measurable_snd.fst).compl.inter
        (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd).compl))

lemma separate_pair (n m : ℕ) :
    ∀ᵐ x ∂(location S n).prod (location S m), separate x.1 x.2 := by
  rw [Measure.ae_prod_iff_ae_ae separate_measurable]
  refine ae_of_all _ fun p => ?_
  filter_upwards [location_clear S m p.1,location_clear S m p.2] with q h₁ h₂
  exact ⟨h₁.1.symm,h₁.2.symm,h₂.1.symm,h₂.2.symm⟩

def inLayers (ω : Sample) := ∀ i, mark i ω ∈ shell i.1
def noTies (ω : Sample) := ∀ i j, i ≠ j → separate (mark i ω) (mark j ω)

lemma inLayers_ae : ∀ᵐ ω ∂sampleLaw S, inLayers ω :=
  ae_all_iff.mpr fun i => (mark_projection S i).quasiMeasurePreserving.ae (location_shell S i.1)

lemma noTies_ae : ∀ᵐ ω ∂sampleLaw S, noTies ω := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h => (h hij).elim
  filter_upwards [(mark_pair S hij).quasiMeasurePreserving.ae (separate_pair S i.1 j.1)] with ω h
  exact fun _ => h

lemma clear_ae (u : ℝ) :
    ∀ᵐ ω ∂sampleLaw S, ∀ i, (mark i ω).1 ≠ u ∧ (mark i ω).2 ≠ u :=
  ae_all_iff.mpr fun i => (mark_projection S i).quasiMeasurePreserving.ae
    (p := fun p => p.1 ≠ u ∧ p.2 ≠ u) (location_clear S i.1 u)

end
end FirstBatch.IV.Poisson.PPP
