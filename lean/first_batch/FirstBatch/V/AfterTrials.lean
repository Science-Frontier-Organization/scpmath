import FirstBatch.V.AfterSplice

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval Classical ENNReal
namespace Retry.After


def stitch (t : ℕ) (p : Tape × Tape) := if t = 0 then p.1 else splice t p

theorem stitch_law (t : ℕ) :
    MeasurePreserving (stitch t) (randomTape.prod randomTape) randomTape := by
  by_cases h : t = 0
  · rw [show stitch t = Prod.fst by funext p; rw [stitch,if_pos h]]
    refine ⟨measurable_fst,?_⟩
    ext s hs
    have a : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Tape) := by ext; simp
    rw [Measure.map_apply measurable_fst hs,a,Measure.prod_prod,measure_univ,mul_one]
  · rw [show stitch t = splice t by funext p; rw [stitch,if_neg h]]
    exact splice_law t

theorem first_stitch (q : I) (t : ℕ) (p : Tape × Tape) :
    firstTime q (stitch t p) = t ↔ firstTime q p.1 = t := by
  cases t with
  | zero => simp [stitch]
  | succ k =>
    rw [first_iff,first_iff]
    have a (i : ℕ) (l : i ≤ k) : stitch (k+1) p i = p.1 i := by
      rw [stitch,if_neg (by omega),splice,if_pos (by omega)]
    rw [a k le_rfl]
    exact and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun h => by rw [a i (le_of_lt h)]

theorem raw_stitch (q : I) (t : ℕ) (p : Tape × Tape) (ht : firstTime q p.1 = t) :
    rawBits q (stitch t p) = bits q t p.2 := by
  funext i
  cases t with
  | zero =>
    simp [rawBits,stitch,bits,coinAt,(never q p.1).mp ht i]
  | succ k =>
    obtain ⟨h₁,h₂⟩ := (first_iff q p.1 k).mp ht
    rcases lt_trichotomy i k with l|rfl|g
    · simp only [rawBits,stitch,if_neg (by omega : k+1 ≠ 0),splice,if_pos (by omega : i < k+1),
        coinAt,if_neg (h₂ _ l),bits,if_pos (Or.inr (show i+1 < k+1 by omega))]
    · simp [rawBits,stitch,splice,bits,coinAt,h₁]
    · simp only [rawBits,stitch,if_neg (by omega : k+1 ≠ 0),splice,if_neg (by omega : ¬i < k+1),
        bits,if_neg (by omega : ¬(k+1 = 0 ∨ i+1 < k+1)),if_neg (by omega : k+1 ≠ i+1)]

def resampleAtFirst (q : I) (p : Tape × Tape) := stitch (firstTime q p.1) p

lemma meas_resampleAtFirst (q : I) : Measurable (resampleAtFirst q) := by
  have h : Measurable (fun z : (Tape × Tape) × ℕ => stitch z.2 z.1) :=
    measurable_from_prod_countable fun k => (stitch_law k).measurable
  exact h.comp (measurable_id.prodMk ((first_law q).measurable.comp measurable_fst))

lemma split_measure (μ : Measure α) {X : α → ℕ} (mx : Measurable X)
    {s : Set α} (hs : MeasurableSet s) :
    (∑' t : ℕ, μ (s ∩ X ⁻¹' {t})) = μ s := by
  have h : (⋃ t : ℕ, s ∩ X ⁻¹' {t}) = s := by ext x; simp
  have d : Pairwise (Function.onFun Disjoint (fun t : ℕ => s ∩ X ⁻¹' {t})) := by
    intro i j e
    exact Set.disjoint_left.mpr fun x a b =>
      e ((show X x = i from a.2).symm.trans b.2)
  rw [←measure_iUnion d (fun t => hs.inter (mx (measurableSet_singleton _))),h]

theorem resample_law (q : I) :
    MeasurePreserving (resampleAtFirst q) (randomTape.prod randomTape) randomTape := by
  have m := meas_resampleAtFirst q
  have r := (first_law q).measurable
  refine ⟨m,?_⟩
  ext s hs
  rw [Measure.map_apply m hs,←split_measure _ (r.comp measurable_fst) (m hs),
    ←split_measure randomTape r hs]
  refine tsum_congr fun t => ?_
  have e : resampleAtFirst q ⁻¹' s ∩ (firstTime q ∘ Prod.fst) ⁻¹' {t} =
      stitch t ⁻¹' (s ∩ firstTime q ⁻¹' {t}) := by
    ext p
    change (resampleAtFirst q p ∈ s ∧ firstTime q p.1 = t) ↔
      (stitch t p ∈ s ∧ firstTime q (stitch t p) = t)
    rw [first_stitch]
    exact and_congr_left fun h => by rw [resampleAtFirst,h]
  rw [e,← Measure.map_apply (stitch_law t).measurable (hs.inter (r (measurableSet_singleton t))),
    (stitch_law t).map_eq]

#print axioms resample_law

end Retry.After

end
end FirstBatch.V
