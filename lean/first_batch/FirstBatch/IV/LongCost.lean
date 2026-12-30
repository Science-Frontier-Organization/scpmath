import FirstBatch.IV.PrefixComparison

/-! # Deleting long intervals by charging inverse pack counts

In place of choosing a maximal set of independent witnesses, we keep
all packs in each interior window. The mean of their reciprocal count
will decay geometrically in the number of whole windows.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι : Type*} {A B D C : Finset ι} {a : ι} {R : ι → ι → Prop}

def inverseCount (R : ι → ι → Prop) (A : Finset ι) := 1/(countPacks R A:ℝ)

lemma inverse_pos (R : ι → ι → Prop) (A : Finset ι) : 0 < inverseCount R A :=
  one_div_pos.mpr (by exact_mod_cast countPacks_pos _ _)

lemma inverse_le (R : ι → ι → Prop) (A : Finset ι) : inverseCount R A ≤ 1 := by
  have h : (1:ℝ) ≤ countPacks R A := by exact_mod_cast countPacks_pos R A
  exact (div_le_iff₀ (zero_lt_one.trans_le h)).mpr (by rwa [one_mul])

lemma inverse_half [DecidableEq ι] (R : ι → ι → Prop) (A : Finset ι) :
    inverseCount R A ≤ (1 + if A = ∅ then 1 else 0) * (1/2:ℝ) := by
  by_cases h : A = ∅
  · rw [if_pos h]
    linarith [inverse_le R A]
  · rw [if_neg h,add_zero,one_mul]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    have h₁ : countPacks R {i} = 2 := by rw [countPacks_pairwise (by simp)]; simp
    have h₂ := countPacks_mono R (singleton_subset_iff.mpr hi)
    rw [h₁] at h₂
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h₂)

variable [DecidableEq ι]

lemma inverse_split (hs : Symmetric R) (hd : Disjoint B C) (hB : B ⊆ A) (hC : C ⊆ A)
    (hc : ∀ i ∈ B, ∀ j ∈ C, R i j) :
    inverseCount R A ≤ inverseCount R B * inverseCount R C := by
  have h := countPacks_mono R (union_subset hB hC)
  rw [countPacks_union hs hd hc] at h
  unfold inverseCount
  rw [div_mul_div_comm,one_mul]
  exact one_div_le_one_div_of_le (mul_pos
    (by exact_mod_cast countPacks_pos R B) (by exact_mod_cast countPacks_pos R C))
      (by exact_mod_cast h)

lemma log_insertion (hs : Symmetric R) (hi : Irreflexive R) (ha : a ∉ A)
    (hB : B ⊆ A) (hc : ∀ i ∈ B, ∀ j, R a j → R i j) :
    logPacks R (insert a A) - logPacks R A ≤ inverseCount R B := by
  have hd : Disjoint B (A.filter (R a)) := disjoint_left.mpr fun i h₁ h₂ =>
    hi i (hc i h₁ i (mem_filter.mp h₂).2)
  have hm := countPacks_mono R (union_subset hB (filter_subset (R a) A))
  rw [countPacks_union hs hd (fun i h₁ j h₂ => hc i h₁ j (mem_filter.mp h₂).2)] at hm
  have hp (S : Finset ι) : 0 < (countPacks R S:ℝ) := by exact_mod_cast countPacks_pos R S
  unfold logPacks
  rw [← Real.log_div (hp _).ne' (hp _).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hp _) (hp _))).trans ?_
  rw [countPacks_insert hs ha,Nat.cast_add,add_div,div_self (hp _).ne',add_comm,add_sub_cancel_right]
  apply (div_le_div_iff₀ (hp _) (hp _)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast hm

def InteriorBound (R : ι → ι → Prop) (r : ι → ℕ) (A D : Finset ι) (w : ℝ) :=
  ∀ a ∈ D, ∃ B ⊆ past r (r a) A,
    (∀ i ∈ B, ∀ j, R a j → R i j) ∧ inverseCount R B ≤ w

theorem weighted_delete (hs : Symmetric R) (hi : Irreflexive R)
    {r : ι → ℕ} {w : ℝ} (hw : 0 ≤ w) (hb : InteriorBound R r A D w)
    (hd : Disjoint A D) (m : ℕ) :
    logPacks R (past r m (A ∪ D)) - logPacks R (past r m A) ≤ D.card*w := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have h₁ := ih (fun i hi => hb i (mem_insert_of_mem hi))
      (hd.mono_right (subset_insert _ _))
    rw [union_insert,card_insert_of_not_mem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases h : r a ≤ m
    · obtain ⟨B,hB,hc,hv⟩ := hb a (mem_insert_self _ _)
      have ht : past r m (insert a (A ∪ D)) = insert a (past r m (A ∪ D)) := by
        simp [past,filter_insert,h]
      have hsub : B ⊆ past r m (A ∪ D) := by
        intro i hi
        obtain ⟨h₁,h₂⟩ := mem_filter.mp (hB hi)
        exact mem_filter.mpr ⟨mem_union_left _ h₁,h₂.trans h⟩
      have hn : a ∉ past r m (A ∪ D) := by
        have hn : a ∉ A := fun h' => disjoint_left.mp hd h' (mem_insert_self _ _)
        simp [past,ha,hn]
      rw [ht]
      linarith [log_insertion hs hi hn hsub hc]
    · rw [show past r m (insert a (A ∪ D)) = past r m (A ∪ D) by simp [past,filter_insert,h]]
      linarith

/-- A single upper sum handles every possible endpoint choice. -/
def interiorSum (n : ℕ) (Long : ℕ → ℕ → Prop) (g : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if Long i j then g i j else 0

lemma interiorSum_nonneg (n : ℕ) (Long : ℕ → ℕ → Prop) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) : 0 ≤ interiorSum n Long g := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact hg i j
  · exact le_rfl

lemma le_interiorSum {Long : ℕ → ℕ → Prop} {g : ℕ → ℕ → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : Long i j) :
    g i j ≤ interiorSum n Long g := by
  have hn (i j : ℕ) : 0 ≤ if Long i j then g i j else 0 := by
    split
    · exact hg i j
    · exact le_rfl
  refine le_trans ?_ (single_le_sum
    (fun a (_ : a ∈ range (n+1)) => sum_nonneg fun b (_ : b ∈ range (n+1)) => hn a b)
    (mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine le_trans ?_ (single_le_sum (fun b (_ : b ∈ range (n+1)) => hn i b)
    (mem_range.mpr (Nat.lt_succ_of_le hj)))
  simp [h]

end
end FirstBatch.IV
