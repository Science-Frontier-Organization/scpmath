import FirstBatch.IV.Collections
import Mathlib.Algebra.BigOperators.Field

/-! # Interval geometry and the exact cut formula

In the Dec 24 PDF (2.9) conflicts with (3.6). The Dec 29 revision
uses the identity below in both places. A chosen crossing
interval excludes its *interior*. The two surviving windows are to its
left and its right. We prove that identity, also allowing endpoint ties.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

/-- Half-open interval `(lo,hi]`. A family is a map from a label type
to intervals, so distinct copies with identical endpoints are allowed. -/
structure Arc (α : Type*) [LinearOrder α] where
  lo : α
  hi : α
  proper : lo < hi

variable {ι α : Type*} [LinearOrder α]

def sep (f : ι → Arc α) (i j : ι) : Prop :=
  (f i).hi ≤ (f j).lo ∨ (f j).hi ≤ (f i).lo

def leftOf (f : ι → Arc α) (A : Finset ι) (u : α) :=
  A.filter fun i => (f i).hi ≤ u

def rightOf (f : ι → Arc α) (A : Finset ι) (u : α) :=
  A.filter fun i => u ≤ (f i).lo

def crosses (f : ι → Arc α) (A : Finset ι) (u : α) :=
  A.filter fun i => (f i).lo < u ∧ u < (f i).hi

def within (f : ι → Arc α) (A : Finset ι) (x y : α) :=
  A.filter fun i => x ≤ (f i).lo ∧ (f i).hi ≤ y

variable (f : ι → Arc α) (A : Finset ι) (u : α)

lemma sep_symm : Symmetric (sep f) := fun _ _ h => Or.symm h

lemma sep_irrefl : Irreflexive (sep f) := by
  intro i
  exact not_or.mpr ⟨not_le_of_gt (f i).proper, not_le_of_gt (f i).proper⟩

variable [DecidableEq ι]

/-- Lemma 2.3, allowing even non-strict containment of distinct witnesses. -/
theorem interior_alternatives {B : Finset ι} {a : ι} (ha : a ∈ A)
    (hB : B ⊆ A.erase a) (hp : (B : Set ι).Pairwise (sep f))
    (hI : ∀ i ∈ B, (f a).lo ≤ (f i).lo ∧ (f i).hi ≤ (f a).hi) :
    0 ≤ logPacks (sep f) A - logPacks (sep f) (A.erase a) ∧
    logPacks (sep f) A - logPacks (sep f) (A.erase a) ≤ 1 / (2 : ℝ) ^ B.card := by
  apply alternatives_log (sep_symm f) (sep_irrefl f) ha hB hp
  intro i hi j hj
  exact Or.imp ((hI i hi).2.trans) (fun h => h.trans (hI i hi).1) hj

lemma sides_product {x y : α} (hxy : x ≤ y) :
    countPacks (sep f) (leftOf f A x ∪ rightOf f A y) =
    countPacks (sep f) (leftOf f A x) * countPacks (sep f) (rightOf f A y) := by
  have hc : ∀ i ∈ leftOf f A x, ∀ j ∈ rightOf f A y, sep f i j :=
    fun i hi j hj => Or.inl ((mem_filter.mp hi).2.trans
      (hxy.trans (mem_filter.mp hj).2))
  exact countPacks_union (sep_symm f)
    (disjoint_left.mpr fun i hi hj => sep_irrefl f i (hc i hi i hj)) hc

lemma compatible_filter (a : ι) :
    A.filter (sep f a) = leftOf f A (f a).lo ∪ rightOf f A (f a).hi := by
  ext i
  simp [sep, leftOf, rightOf]
  tauto

/-- Add-one formula (3.31) for the unlogged count. -/
theorem add_one_count {a : ι} (ha : a ∉ A) :
    countPacks (sep f) (insert a A) = countPacks (sep f) A +
      countPacks (sep f) (leftOf f A (f a).lo) *
      countPacks (sep f) (rightOf f A (f a).hi) := by
  rw [countPacks_insert (sep_symm f) ha, compatible_filter, sides_product f A (f a).proper.le]

lemma log_sides_le {x y : α} (hxy : x ≤ y) :
    logPacks (sep f) (leftOf f A x) + logPacks (sep f) (rightOf f A y) ≤
    logPacks (sep f) A := by
  have h₁ : (0 : ℝ) < countPacks (sep f) (leftOf f A x) := by
    exact_mod_cast countPacks_pos _ _
  have h₂ : (0 : ℝ) < countPacks (sep f) (rightOf f A y) := by
    exact_mod_cast countPacks_pos _ _
  unfold logPacks
  rw [← Real.log_mul h₁.ne' h₂.ne', ← Nat.cast_mul, ← sides_product f A hxy]
  exact logPacks_mono _ (union_subset (filter_subset _ _) (filter_subset _ _))

def outsideGap (a : ι) : ℝ :=
  logPacks (sep f) A - logPacks (sep f) (leftOf f A (f a).lo) -
    logPacks (sep f) (rightOf f A (f a).hi)

lemma outsideGap_nonneg (a : ι) : 0 ≤ outsideGap f A a := by
  unfold outsideGap
  linarith [log_sides_le f A (f a).proper.le]

/-- Add-one formula (3.32) for the logarithmic count. -/
theorem add_one_log {a : ι} (ha : a ∉ A) :
    logPacks (sep f) (insert a A) - logPacks (sep f) A =
    Real.log (1 + Real.exp (-outsideGap f A a)) := by
  have h (B : Finset ι) : (0 : ℝ) < countPacks (sep f) B := by
    exact_mod_cast countPacks_pos _ _
  unfold outsideGap logPacks
  rw [← Real.log_div (h _).ne' (h A).ne', add_one_count f A ha,
    Nat.cast_add, Nat.cast_mul, add_div, div_self (h A).ne']
  rw [show ∀ x y z : ℝ, -(x - y - z) = y + z - x by intros; ring,
    Real.exp_sub, Real.exp_add, Real.exp_log (h _), Real.exp_log (h _),
    Real.exp_log (h _)]

/-- The corrected Lemma 2.4 and the count identity in (3.6). -/
theorem cut_count :
    countPacks (sep f) A =
      countPacks (sep f) (leftOf f A u) * countPacks (sep f) (rightOf f A u) +
      ∑ a ∈ crosses f A u, countPacks (sep f) (leftOf f A (f a).lo) *
        countPacks (sep f) (rightOf f A (f a).hi) := by
  let S := leftOf f A u ∪ rightOf f A u
  have hs : S ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have he : A = S ∪ crosses f A u := by
    ext i
    simp only [S, leftOf, rightOf, crosses, mem_filter, mem_union]
    have h₁ := le_or_gt (f i).hi u
    have h₂ := le_or_gt u (f i).lo
    tauto
  have hd : Disjoint S (crosses f A u) := by
    apply disjoint_left.mpr
    intro i hi hc
    obtain ⟨_, h₁,h₂⟩ := mem_filter.mp hc
    rcases mem_union.mp hi with hi | hi
    · exact not_le_of_gt h₂ (mem_filter.mp hi).2
    · exact not_le_of_gt h₁ (mem_filter.mp hi).2
  have hc : ∀ i ∈ crosses f A u, ∀ j ∈ crosses f A u, ¬sep f i j := by
    intro i hi j hj
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hj
    exact not_or.mpr ⟨not_le_of_gt (h₃.trans h₂), not_le_of_gt (h₁.trans h₄)⟩
  calc
    _ = countPacks (sep f) (S ∪ crosses f A u) := congrArg _ he
    _ = _ := by
      rw [countPacks_choices (sep_symm f) hd hc]
      refine congrArg₂ (· + ·) (sides_product f A (le_refl u)) ?_
      apply sum_congr rfl
      intro a ha
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ha
      have hf : S.filter (sep f a) = A.filter (sep f a) := by
        ext i
        simp only [mem_filter]
        refine ⟨fun h => ⟨hs h.1,h.2⟩, fun h => ⟨?_,h.2⟩⟩
        rcases h.2 with h'|h'
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h.1, h₂.le.trans h'⟩))
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h.1, h'.trans h₁.le⟩))
      rw [hf, compatible_filter, sides_product f A (f a).proper.le]

def cutDefect : ℝ :=
  logPacks (sep f) A - logPacks (sep f) (leftOf f A u) -
    logPacks (sep f) (rightOf f A u)

lemma cutDefect_nonneg : 0 ≤ cutDefect f A u := by
  unfold cutDefect
  linarith [log_sides_le f A (le_refl u)]

def cutWeight (a : ι) : ℝ :=
  ((countPacks (sep f) (leftOf f A (f a).lo) : ℝ) *
   countPacks (sep f) (rightOf f A (f a).hi)) /
  ((countPacks (sep f) (leftOf f A u) : ℝ) * countPacks (sep f) (rightOf f A u))

lemma cut_exp :
    Real.exp (cutDefect f A u) = 1 + ∑ a ∈ crosses f A u, cutWeight f A u a := by
  have h (B : Finset ι) : (0 : ℝ) < countPacks (sep f) B := by
    exact_mod_cast countPacks_pos _ _
  unfold cutDefect logPacks cutWeight
  rw [sub_sub, Real.exp_sub, Real.exp_add, Real.exp_log (h _), Real.exp_log (h _),
    Real.exp_log (h _), cut_count f A u, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    add_div, div_self (mul_pos (h _) (h _)).ne', sum_div]
  simp

lemma cutDefect_le : cutDefect f A u ≤ ∑ a ∈ crosses f A u, cutWeight f A u a := by
  linarith [Real.add_one_le_exp (cutDefect f A u), cut_exp f A u]

lemma count_inside_product {x : α} (hxu : x ≤ u) :
    countPacks (sep f) (leftOf f A x) * countPacks (sep f) (within f A x u) ≤
    countPacks (sep f) (leftOf f A u) := by
  have h₁ : leftOf f (leftOf f A u) x = leftOf f A x := by
    ext i
    simp only [leftOf, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hxu⟩,h.2⟩⟩
  have h₂ : rightOf f (leftOf f A u) x = within f A x u := by
    ext i
    simp [rightOf, leftOf, within]
    tauto
  rw [← h₁, ← h₂, ← sides_product f _ (le_refl x)]
  exact countPacks_mono _ (union_subset (filter_subset _ _) (filter_subset _ _))

lemma count_inside_product' {y : α} (huy : u ≤ y) :
    countPacks (sep f) (within f A u y) * countPacks (sep f) (rightOf f A y) ≤
    countPacks (sep f) (rightOf f A u) := by
  have h₁ : leftOf f (rightOf f A u) y = within f A u y := by
    ext i
    simp [leftOf, rightOf, within, and_assoc]
  have h₂ : rightOf f (rightOf f A u) y = rightOf f A y := by
    ext i
    simp only [rightOf, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,huy.trans h.2⟩,h.2⟩⟩
  rw [← h₁, ← h₂, ← sides_product f _ (le_refl y)]
  exact countPacks_mono _ (union_subset (filter_subset _ _) (filter_subset _ _))

/-- Each crossing contribution is discounted by the alternatives
available inside the two halves of the crossing interval, as in (3.8). -/
lemma cutWeight_le {a : ι} (ha : a ∈ crosses f A u) :
    cutWeight f A u a ≤
      1 / ((countPacks (sep f) (within f A (f a).lo u) : ℝ) *
        countPacks (sep f) (within f A u (f a).hi)) := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ha
  have h (B : Finset ι) : (0 : ℝ) < countPacks (sep f) B := by
    exact_mod_cast countPacks_pos _ _
  unfold cutWeight
  rw [div_le_div_iff₀ (mul_pos (h _) (h _)) (mul_pos (h _) (h _)), one_mul]
  have hc := Nat.mul_le_mul (count_inside_product f A u h₁.le) (count_inside_product' f A u h₂.le)
  rw [mul_comm (countPacks (sep f) (within f A u (f a).hi)), mul_mul_mul_comm] at hc
  exact_mod_cast hc

lemma cutWeight_le_witnesses {a : ι} (ha : a ∈ crosses f A u)
    {L R : Finset ι} (hl : L ⊆ within f A (f a).lo u) (hr : R ⊆ within f A u (f a).hi)
    (hpl : (L : Set ι).Pairwise (sep f)) (hpr : (R : Set ι).Pairwise (sep f)) :
    cutWeight f A u a ≤ 1 / (2 : ℝ) ^ (L.card + R.card) := by
  refine (cutWeight_le f A u ha).trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [pow_add]
  exact_mod_cast Nat.mul_le_mul
    ((countPacks_pairwise hpl).symm.le.trans (countPacks_mono _ hl))
    ((countPacks_pairwise hpr).symm.le.trans (countPacks_mono _ hr))

end
end FirstBatch.IV
