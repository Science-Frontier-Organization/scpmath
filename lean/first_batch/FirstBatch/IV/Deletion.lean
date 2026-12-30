import FirstBatch.IV.Intervals

/-! # Simultaneous control of a sequence of deletions

Witnesses are required to stay in the retained family at the step at
which their long interval is removed. The resulting estimate is pointwise
in the prefix and uses only the sizes of the full deletion sets.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι : Type*} [DecidableEq ι] {R : ι → ι → Prop} {A D : Finset ι}

lemma logPacks_insert_le (sym : Symmetric R) (A : Finset ι) (a : ι) :
    logPacks R (insert a A) - logPacks R A ≤ Real.log 2 := by
  by_cases ha : a ∈ A
  · rw [insert_eq_of_mem ha, sub_self]
    exact Real.log_nonneg (by norm_num)
  · have h := (le_abs_self _).trans (deletion_log sym (insert a A) a)
    simpa [ha] using h

lemma delete_cost (sym : Symmetric R) (A D : Finset ι) :
    logPacks R (A ∪ D) - logPacks R A ≤ D.card * Real.log 2 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [union_insert, card_insert_of_not_mem ha, Nat.cast_add, Nat.cast_one]
    linarith [logPacks_insert_le sym (A ∪ D) a]

/-- Prefix specified by the right endpoint's index. -/
def past (rank : ι → ℕ) (m : ℕ) (A : Finset ι) := A.filter fun i => rank i ≤ m

lemma past_union (rank : ι → ℕ) (m : ℕ) (A D : Finset ι) :
    past rank m (A ∪ D) = past rank m A ∪ past rank m D := filter_union _ _ _

def Certified (R : ι → ι → Prop) (rank : ι → ℕ)
    (A D : Finset ι) (h : ℕ) : Prop :=
  ∀ a ∈ D, ∃ W : Finset ι, W ⊆ past rank (rank a) A ∧ h ≤ W.card ∧
    (W : Set ι).Pairwise R ∧ ∀ i ∈ W, ∀ j, R a j → R i j

lemma certified_delete (sym : Symmetric R) (irr : Irreflexive R)
    {rank : ι → ℕ} {h : ℕ} (hc : Certified R rank A D h)
    (hd : Disjoint A D) (m : ℕ) :
    logPacks R (past rank m (A ∪ D)) - logPacks R (past rank m A) ≤
      D.card * (1 / (2:ℝ)^h) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have ih' := ih (fun i hi => hc i (mem_insert_of_mem hi))
      (hd.mono_right (subset_insert a D))
    rw [card_insert_of_not_mem ha, Nat.cast_add, Nat.cast_one, union_insert]
    by_cases ham : rank a ≤ m
    · let S := past rank m (A ∪ D)
      have he : past rank m (insert a (A ∪ D)) = insert a S := by
        simp [S,past,filter_insert,ham]
      have hn : a ∉ S := by
        have hn' : a ∉ A := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
        simp [S,past,hn',ha]
      obtain ⟨W,hW,hcW,hpW,hout⟩ := hc a (mem_insert_self _ _)
      have hsub : W ⊆ (insert a S).erase a := by
        rw [erase_insert hn]
        intro i hi
        obtain ⟨hiA,hir⟩ := mem_filter.mp (hW hi)
        exact mem_filter.mpr ⟨mem_union_left D hiA, hir.trans ham⟩
      have hh := (alternatives_log sym irr (mem_insert_self a S) hsub hpW hout).2
      rw [erase_insert hn] at hh
      have hw := one_div_le_one_div_of_le (show 0 < (2:ℝ)^h by positivity)
        (pow_le_pow_right₀ (by norm_num) hcW)
      rw [he]
      change logPacks R S - _ ≤ _ at ih'
      linarith
    · rw [show past rank m (insert a (A ∪ D)) = past rank m (A ∪ D) by
        simp [past, filter_insert, ham]]
      exact ih'.trans (mul_le_mul_of_nonneg_right (by simp) (by positivity))

lemma past_cost (sym : Symmetric R) (rank : ι → ℕ) (m : ℕ) (A D : Finset ι) :
    logPacks R (past rank m (A ∪ D)) - logPacks R (past rank m A) ≤
      D.card * Real.log 2 := by
  rw [past_union]
  apply (delete_cost sym _ _).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ D))
    (Real.log_nonneg (by norm_num))

end
end FirstBatch.IV
