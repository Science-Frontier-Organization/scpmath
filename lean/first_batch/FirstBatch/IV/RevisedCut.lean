import FirstBatch.IV.Intervals
import Mathlib.Tactic.NormNum

namespace FirstBatch.IV.Revised
open Finset Filter Topology
open scoped Classical
noncomputable section


/-! Author's revision dated 29 December 2026, Lemma 2.4.
The labels need not be intervals. The map from labels to endpoints
need not be injective, and u may coincide with an endpoint. -/

variable {ι α : Type*} [LinearOrder α]

def Z (f : ι → Arc α) (A : Finset ι) (s t : α) :=
  countPacks (sep f) (within f A s t)

theorem emptyWindow (f : ι → Arc α) (A : Finset ι) (u : α) : Z f A u u = 1 := by
  have e : within f A u u = ∅ := by
    ext i
    simp only [within,mem_filter,not_mem_empty,iff_false]
    rintro ⟨_,l,r⟩
    exact (not_le.mpr (f i).proper) (r.trans l)
  rw [Z,e,countPacks_empty]

theorem eq29 (f : ι → Arc α) (A : Finset ι) {s u t : α}
    (bounds : ∀ i ∈ A, s ≤ (f i).lo ∧ (f i).hi ≤ t) (_cut : s ≤ u ∧ u ≤ t) :
    countPacks (sep f) A = Z f A s u * Z f A u t +
      ∑ a ∈ crosses f A u, Z f A s (f a).lo * Z f A (f a).hi t := by
  have left (v) : within f A s v = leftOf f A v := by
    ext i
    simp only [within,leftOf,mem_filter]
    exact and_congr_right fun h => and_iff_right (bounds i h).1
  have right (v) : within f A v t = rightOf f A v := by
    ext i
    simp only [within,rightOf,mem_filter]
    exact and_congr_right fun h => and_iff_left (bounds i h).2
  simp only [Z,left,right]
  exact cut_count f A u

inductive Label
  | left | through | inside | right
  deriving DecidableEq

namespace Example
open Label

def I : Label → Arc ℝ
  | left => ⟨0,1,by norm_num⟩
  | through => ⟨2,6,by norm_num⟩
  | inside => ⟨3,4,by norm_num⟩
  | right => ⟨7,8,by norm_num⟩

def family : Finset Label := {left,through,inside,right}

lemma range_ok : ∀ i ∈ family, 0 ≤ (I i).lo ∧ (I i).hi ≤ 8 := by
  intro i _
  cases i <;> norm_num [I]

lemma split_at_five : crosses I family 5 = {through} := by
  ext i
  cases i <;> norm_num [crosses,I,family] <;> decide

lemma count (B : Finset Label) (h : through ∉ B) : countPacks (sep I) B = 2^B.card := by
  apply countPacks_pairwise
  intro i hi j hj neq
  change i ∈ B at hi
  change j ∈ B at hj
  cases i <;> cases j <;> first | contradiction | norm_num [sep,I]

/-- All four finite window counts and the total in the new example. -/
theorem twelve :
    Z I family 0 5 = 4 ∧ Z I family 5 8 = 2 ∧
    Z I family 0 2 = 2 ∧ Z I family 6 8 = 2 ∧
    countPacks (sep I) family = 12 := by
  have a : within I family 0 5 = {left,inside} := by
    ext i; cases i <;> norm_num [within,I,family] <;> decide
  have b : within I family 5 8 = {right} := by
    ext i; cases i <;> norm_num [within,I,family] <;> decide
  have c : within I family 0 2 = {left} := by
    ext i; cases i <;> norm_num [within,I,family] <;> decide
  have d : within I family 6 8 = {right} := by
    ext i; cases i <;> norm_num [within,I,family] <;> decide
  have e := eq29 I family (u:=5) range_ok (by norm_num)
  rw [split_at_five,sum_singleton] at e
  rw [e]
  simp only [Z,I,a,b,c,d]
  rw [count _ (by simp),count _ (by simp),count _ (by simp)]
  rw [show ({left,inside} : Finset Label).card = 2 by decide]
  norm_num

#print axioms eq29
#print axioms twelve
end Example
end
end FirstBatch.IV.Revised
