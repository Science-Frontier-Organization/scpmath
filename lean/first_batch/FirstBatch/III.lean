import FirstBatch.III.Matching
import FirstBatch.III.FlowWitness
import FirstBatch.III.Randomized
import FirstBatch.III.Ranges
import FirstBatch.III.Program
import FirstBatch.III.Marginals
import FirstBatch.III.Counts
import FirstBatch.III.Values
import FirstBatch.III.Asymptotic
import FirstBatch.III.Prior
import FirstBatch.III.PriorMinimax
import FirstBatch.III.Minimax
import FirstBatch.III.ZeroLoss
import FirstBatch.III.Confidence
import FirstBatch.III.TranslatedWithheld
import FirstBatch.III.TranslatedParity
import FirstBatch.III.ConfidenceRaw
import FirstBatch.III.FigureOne
import FirstBatch.III.PublicBorel
import FirstBatch.III.PrefixCode
import FirstBatch.III.PrefixBasis
import FirstBatch.III.Perturb

/-! # III. Binary Mediation Chains and Hypercube Domination

The numbered statements are `theorem1`, `proposition2`, `lemma3`,
`corollary4`, `proposition5`, `proposition6`, `theorem7` and
`theorem7_raw_square`. The independent beta-prior derivation of the latter is
`Prior.theorem7_raw_square`. See III.md for the companion statements and the
correspondence to each section. -/

namespace FirstBatch.III

/-- Proposition 2 includes the simultaneous profile and the sharp ranges,
with a linear count of real arithmetic operations and comparisons. -/
theorem proposition2 {n : ℕ} {H : Adjacent.Tables n} (hc : Adjacent.Consistent H) :
    (∀ φ, (∃ w, Adjacent.report w = H ∧ Adjacent.phi w = φ ∧ Adjacent.Pure w) ↔
      Adjacent.pureConstraints H φ) ∧
    ((Adjacent.feasible H).val = true ↔ ∃ w, Adjacent.report w = H ∧ Adjacent.Pure w) ∧
    (∀ i v, ((Adjacent.ranges H).val i).has v ↔
      ∃ w, Adjacent.report w = H ∧ Adjacent.Pure w ∧ Adjacent.phi w i = v) ∧
    (Adjacent.feasible H).work = 7 + 24*n ∧ (Adjacent.ranges H).work = 6 + 24*n :=
  ⟨Adjacent.proposition2 hc, Adjacent.feasible_exact hc, Adjacent.ranges_exact hc,
    Adjacent.feasible_work H, Adjacent.ranges_work H⟩

/-- Lemma 3 for both orientations of a slice. -/
theorem lemma3 {d a n : ℕ} (L : Layout d a n) {h : Fin (n+1) → Fin (a+1)}
    (hs : Function.Surjective h) {c : Cost} {f g : Word d → ℝ} (ht : Tight c.fare f g)
    (s : Word a) (b : Bit) :
    (∀ t, (∀ w, Near t w → |g (L.onSlice h s (b+1) w) - g (L.onSlice h s b t)| ≤ 1) ∧
      ∃ w, Near t w ∧ g (L.onSlice h s (b+1) w) ≤ g (L.onSlice h s b t)) ∧
    (∑ t, (g (L.onSlice h s (b+1) t) - g (L.onSlice h s b t))) ≤ (2:ℝ)^n - gamma n := by
  rw [Finset.sum_sub_distrib]
  exact ⟨L.slice_local hs ht s b, L.slice_potential hs ht s b⟩

end FirstBatch.III
