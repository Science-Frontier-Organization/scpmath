import FirstBatch.IV.PrefixComparison

/-! # Matching by counts in rectangles

A survivor can be paired with a slot of the same rectangle whenever that
rectangle is represented on the discrete side. The count discrepancy pays
for unmatched slots. A deleted Poisson interval costs at most one further
slot, giving the factor two in front of the collision removals.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Boxes
noncomputable section

variable {ι τ κ : Type*} [DecidableEq κ]
  {A : Finset ι} {B S E : Finset τ} {U : Finset κ} {f : ι → κ} {g : τ → κ}

def bucket (f : ι → κ) (A : Finset ι) (r : κ) := A.filter fun i => f i = r

def count (f : ι → κ) (A : Finset ι) (r : κ) := ((bucket f A r).card:ℝ)

lemma count_nn (f : ι → κ) (A : Finset ι) (r : κ) : 0 ≤ count f A r :=
  Nat.cast_nonneg _

lemma sum_count_le (f : ι → κ) (A : Finset ι) (U : Finset κ) :
    ∑ r ∈ U, count f A r ≤ A.card := by
  unfold count bucket
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

lemma sum_count (h : ∀ i ∈ A, f i ∈ U) : ∑ r ∈ U, count f A r = A.card := by
  unfold count bucket
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,filter_true_of_mem h]

variable [DecidableEq τ]

def retained (f : ι → κ) (g : τ → κ) (A : Finset ι) (B E : Finset τ) :=
  (B \ E).filter fun y => ∃ i ∈ A, f i = g y

lemma retain_count (f : ι → κ) (g : τ → κ) (A : Finset ι) (B E : Finset τ) (r : κ) :
    count f A r + count g B r - 2 * count g (retained f g A B E) r ≤
      |count f A r - count g B r| + 2 * count g E r := by
  by_cases h : ∃ i ∈ A, f i = r
  · obtain ⟨i,hi,he⟩ := h
    have hs : bucket g B r ⊆ bucket g (retained f g A B E) r ∪ bucket g E r := by
      intro y hy
      obtain ⟨hy,hr⟩ := mem_filter.mp hy
      by_cases he' : y ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨he',hr⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hy,he'⟩,i,hi,he.trans hr.symm⟩,hr⟩)
    have hc : count g B r ≤ count g (retained f g A B E) r + count g E r := by
      unfold count
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    linarith [le_abs_self (count f A r - count g B r)]
  · have he : bucket f A r = ∅ := by
      ext i
      exact iff_of_false (fun hi => h ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩) (by simp)
    have h₀ : count f A r = 0 := by simp [count,he]
    linarith [neg_le_abs (count f A r - count g B r),count_nn g E r,
      count_nn g (retained f g A B E) r]

def variation (f : ι → κ) (g : τ → κ) (A : Finset ι) (B : Finset τ) (U : Finset κ) :=
  ∑ r ∈ U, |count f A r - count g B r|

lemma retain_total (ha : ∀ i ∈ A, f i ∈ U) (hb : ∀ y ∈ B, g y ∈ U) (E : Finset τ) :
    (A.card:ℝ) + B.card - 2*(retained f g A B E).card ≤
      variation f g A B U + 2*E.card := by
  have hu : ∀ y ∈ retained f g A B E, g y ∈ U :=
    fun y hy => hb y (mem_sdiff.mp (mem_filter.mp hy).1).1
  have h := sum_le_sum (s := U) fun r _ => retain_count f g A B E r
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_count ha,sum_count hb,sum_count hu] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_count_le g E U)
    (by norm_num)))

end
end FirstBatch.IV.Boxes
