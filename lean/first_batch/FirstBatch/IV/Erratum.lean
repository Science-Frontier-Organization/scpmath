import FirstBatch.IV.Intervals

/-! # A witness to the Dec 24 printing error in (2.9)

The Dec 29 version corrects the windows. See RevisedCut.lean.

Take the real intervals (0,1] and (2,6], with the cut at 4. There
are four valid packs. Counting the two *inside* windows gives three.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

def printedCutRHS {ι α : Type*} [LinearOrder α]
    (f : ι → Arc α) (A : Finset ι) (u : α) :=
  countPacks (sep f) (leftOf f A u) * countPacks (sep f) (rightOf f A u) +
  ∑ a ∈ crosses f A u, countPacks (sep f) (within f A (f a).lo u) *
    countPacks (sep f) (within f A u (f a).hi)

def exampleArc : Bool → Arc ℝ
  | false => ⟨2,6,by norm_num⟩
  | true  => ⟨0,1,by norm_num⟩

theorem printed_cut_counterexample :
    (∀ i, (exampleArc i).lo ≠ 4 ∧ (exampleArc i).hi ≠ 4) ∧
    countPacks (sep exampleArc) univ = 4 ∧
    printedCutRHS exampleArc univ 4 = 3 := by
  have h : (Set.univ : Set Bool).Pairwise (sep exampleArc) := by
    intro i _ j _ hne
    cases i <;> cases j <;> norm_num [sep,exampleArc] at *
  have hp (S : Finset Bool) : countPacks (sep exampleArc) S = 2 ^ S.card :=
    countPacks_pairwise (h.mono (Set.subset_univ _))
  have hL : leftOf exampleArc univ 4 = {true} := by
    ext i
    cases i <;> norm_num [leftOf, exampleArc]
  have hR : rightOf exampleArc univ 4 = ∅ := by
    ext i
    cases i <;> norm_num [rightOf, exampleArc]
  have hC : crosses exampleArc univ 4 = {false} := by
    ext i
    cases i <;> norm_num [crosses, exampleArc]
  have hx : within exampleArc univ 2 4 = ∅ := by
    ext i
    cases i <;> norm_num [within, exampleArc]
  have hy : within exampleArc univ 4 6 = ∅ := by
    ext i
    cases i <;> norm_num [within, exampleArc]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [exampleArc]
  · norm_num [hp]
  · rw [printedCutRHS, hL, hR, hC, sum_singleton]
    simp only [exampleArc, hx, hy]
    norm_num [hp]

end
end FirstBatch.IV
