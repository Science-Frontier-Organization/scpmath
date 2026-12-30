import FirstBatch.IV.PPPMatchCost
import FirstBatch.IV.PPPMatchProjection

/-! # One coupling, with an independent supply of points outside the short region -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Discrepancy Finset
open scoped Classical NNReal ENNReal
noncomputable section

abbrev Joint := Sample × PPP.Sample

def background : PPP.Source := ⟨volume,intensity_volume⟩

def joint (b n : ℕ) : Measure Joint :=
  (prob b (cutoff n)).prod (PPP.sampleLaw background)

instance joint_prob (b n : ℕ) : IsProbabilityMeasure (joint b n) := by
  unfold joint
  infer_instance

def ptr (b : ℕ) (ω : Joint) : FirstBatch.IV.Sample b := pointers b ω.1

def cost₁ (b n : ℕ) (ω : Joint) : ℝ := T₁ b n (takeTrial ω.1)
def cost₂ (b n : ℕ) (ω : Joint) : ℝ := T₂ b n (cutoff n) ω.1

def c₁ (p : ℝ) := normConst ⌈p⌉₊
def c₂ (p : ℝ) := costConst ⌈p⌉₊ ^ ((⌈p⌉₊:ℕ):ℝ)⁻¹

lemma c₁_nonneg (p : ℝ) : 0 ≤ c₁ p := normConst_nonneg _
lemma c₂_nonneg (p : ℝ) : 0 ≤ c₂ p := Real.rpow_nonneg (costConst_nonneg _) _

lemma cost₁_nonneg (b n : ℕ) (ω : Joint) : 0 ≤ cost₁ b n ω := total_nonneg _ _
lemma cost₂_nonneg (b n : ℕ) (ω : Joint) : 0 ≤ cost₂ b n ω := Nat.cast_nonneg _

lemma first_law (b n : ℕ) : MeasurePreserving Prod.fst (joint b n) (prob b (cutoff n)) :=
  ⟨measurable_fst,Measure.fst_prod⟩

lemma second_law (b n : ℕ) : MeasurePreserving Prod.snd (joint b n) (PPP.sampleLaw background) :=
  ⟨measurable_snd,Measure.snd_prod⟩

variable {b : ℕ} {p : ℝ}

theorem ptr_law (hb : 0 < b) (n : ℕ) : MeasurePreserving (ptr b) (joint b n) (pointerLaw b) :=
  (pointers_law hb _).comp (first_law b n)

theorem cost₁_bound (hb : 0 < b) (hp : 1 ≤ p) (n : ℕ) :
    MemLp (cost₁ b n) (ENNReal.ofReal p) (joint b n) ∧
    eLpNorm (cost₁ b n) (ENNReal.ofReal p) (joint b n) ≤
      ENNReal.ofReal (c₁ p * (1 + Real.log ((n:ℝ)+2))^5) := by
  obtain ⟨hm,he⟩ := lemma53_matched hb hp n
  exact ⟨hm.comp_measurePreserving (first_law b n),
    (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (first_law b n)).trans_le he⟩

theorem cost₂_bound (hb : 0 < b) (hp : 1 ≤ p) (n : ℕ) :
    MemLp (cost₂ b n) (ENNReal.ofReal p) (joint b n) ∧
    eLpNorm (cost₂ b n) (ENNReal.ofReal p) (joint b n) ≤
      ENNReal.ofReal (c₂ p * (1 + Real.log ((n:ℝ)+2))^5) := by
  obtain ⟨hm,he⟩ := lemma55 hb hp n
  exact ⟨hm.comp_measurePreserving (first_law b n),
    (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (first_law b n)).trans_le he⟩

end
end FirstBatch.IV.Poisson.Marked
