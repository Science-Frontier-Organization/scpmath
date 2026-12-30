import FirstBatch.II.InformationMeasurable

/-!
# Entropies conditioned on the public seed

For each public value s, the joint distribution of the input and the message
is the product of the uniform prior and the kernel a s. We integrate its
conditional entropies over the given seed law P. These definitions use no
entropy of the seed itself and allow a nonatomic public law.
-/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

section Definitions
variable (P : Measure Ω) (a : Ω → Channel k b)

/-- H(Z | U), where Z is uniform independently of U. -/
def givenSeed (k : ℕ) := ∫ _s : Ω, H (fair k) ∂P

/-- H(M | U). -/
def messageGivenSeed := ∫ s, H (sent (a s)) ∂P

/-- H(M | Z,U). -/
def messageGivenInput := ∫ s, encoding (a s) ∂P

/-- H(Z | M,U), averaging the full word posterior. -/
def givenMessage := ∫ s, after (a s) ∂P

/-- H(Zⱼ | M,U), averaging the posterior of coordinate j. -/
def bitGivenMessage (j : Fin k) := ∫ s, afterBit (a s) j ∂P

/-- Conditional mutual information I(Z; M | U) in bits. -/
def mutualInfo := givenSeed P k - givenMessage P a

/-- Error probability of the optimal predictor based on (M,U). -/
def errorGivenMessage (j : Fin k) := ∫ s, bestError (a s) j ∂P

/-- The inequalities on page 5 for one fixed choice of encoder. -/
structure Bounds (ε : ℝ) : Prop where
  uniform : givenSeed P k = k
  identity : mutualInfo P a = messageGivenSeed P a - messageGivenInput P a
  optimum : ∀ j, errorGivenMessage P a j ≤ ε
  bit_bound : ∀ j, bitGivenMessage P a j ≤ h₂ ε
  subadditive : givenMessage P a ≤ ∑ j, bitGivenMessage P a j
  chain :
    (rate ε) * k ≤ (k:ℝ) - ∑ j, bitGivenMessage P a j ∧
    (k:ℝ) - ∑ j, bitGivenMessage P a j ≤ mutualInfo P a ∧
    mutualInfo P a ≤ messageGivenSeed P a ∧
    messageGivenSeed P a ≤ b

end Definitions

variable {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → Channel k b}

@[simp] theorem uniform_given_seed (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) :
    givenSeed P k = k := by simp [givenSeed]

omit [IsProbabilityMeasure P] in
theorem Bounds.lower {ε : ℝ} (h : Bounds P a ε) : rate ε * k ≤ b :=
  h.chain.1.trans (h.chain.2.1.trans (h.chain.2.2.1.trans h.chain.2.2.2))

namespace Regular
variable (ha : Regular a)
include ha

theorem chain_integral :
    givenSeed P k + messageGivenInput P a = messageGivenSeed P a + givenMessage P a := by
  unfold givenSeed messageGivenInput messageGivenSeed givenMessage
  rw [← integral_add (integrable_const _) ha.encoding_integrable,
    ← integral_add ha.message_integrable ha.after_integrable]
  exact integral_congr_ae (ae_of_all _ fun s => chain_rule (a s))

theorem mutual_message :
    mutualInfo P a = messageGivenSeed P a - messageGivenInput P a := by
  unfold mutualInfo
  linarith only [ha.chain_integral (P := P)]

theorem mutual_bound :
    mutualInfo P a ≤ messageGivenSeed P a ∧ messageGivenSeed P a ≤ b := by
  constructor
  · rw [ha.mutual_message]
    exact sub_le_self _ (integral_nonneg (fun s => (encoding_bounds (a s)).1))
  · exact (integral_mono ha.message_integrable (integrable_const (b:ℝ))
      (fun s => entropy_le_bits (sent (a s)))).trans_eq (by simp)

theorem conditional_subadditive :
    givenMessage P a ≤ ∑ j, bitGivenMessage P a j := by
  have hi (j : Fin k) (_ : j ∈ (univ : Finset (Fin k))) :
      Integrable (fun s => afterBit (a s) j) P := ha.bit_integrable j
  have hs := integrable_finset_sum (f := fun j s => afterBit (a s) j) univ hi
  exact (integral_mono ha.after_integrable hs (fun s => after_subadditive (a s))).trans_eq
    (integral_finset_sum (f := fun j s => afterBit (a s) j) univ hi)

theorem assemble {ε : ℝ}
    (ho : ∀ j, errorGivenMessage P a j ≤ ε)
    (hc : ∀ j, bitGivenMessage P a j ≤ h₂ ε) : Bounds P a ε := by
  have hs := ha.conditional_subadditive (P := P)
  refine ⟨uniform_given_seed ..,ha.mutual_message,ho,hc,hs,?_,?_,ha.mutual_bound⟩
  · calc
      rate ε * k = (k:ℝ) - ∑ _j : Fin k, h₂ ε := by simp [rate]; ring
      _ ≤ _ := sub_le_sub_left (sum_le_sum (fun j _ => hc j)) _
  · rw [mutualInfo,uniform_given_seed]
    exact sub_le_sub_left hs _

end Regular

end
end FirstBatch.II.Information
