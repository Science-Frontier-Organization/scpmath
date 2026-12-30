import FirstBatch.IV.FiniteLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Exact laws of occupied boxes

`bits p A` is the probability law on subsets of A obtained by independent
retention at the heterogeneous probabilities p. All identities, including
splitting and absence probabilities, are proved from the finite sums.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

abbrev Chances (ι : Type*) := ι → Set.Icc (0:ℝ) 1

variable {ι : Type*} [DecidableEq ι] (p : Chances ι)

def bitMass (A S : Finset ι) := ∏ i ∈ A, if i ∈ S then (p i:ℝ) else 1 - (p i:ℝ)

private def bitSum (A : Finset ι) (f : Finset ι → ℝ) :=
  ∑ S ∈ A.powerset, bitMass p A S * f S

variable {A B : Finset ι} {i : ι}

lemma bitMass_insert_miss (hi : i ∉ A) {S : Finset ι} (hs : S ⊆ A) :
    bitMass p (insert i A) S = (1 - (p i:ℝ)) * bitMass p A S := by
  have hn : i ∉ S := fun h => hi (hs h)
  rw [bitMass, prod_insert hi, if_neg hn]
  rfl

lemma bitMass_insert_hit (hi : i ∉ A) (S : Finset ι) :
    bitMass p (insert i A) (insert i S) = (p i:ℝ) * bitMass p A S := by
  rw [bitMass, prod_insert hi, if_pos (mem_insert_self _ _), bitMass]
  congr 1
  apply prod_congr rfl
  intro j hj
  have hne : j ≠ i := fun he => hi (he ▸ hj)
  simp [hne]

private lemma bitSum_insert (hi : i ∉ A) (f : Finset ι → ℝ) :
    bitSum p (insert i A) f = (1 - (p i:ℝ)) * bitSum p A f +
      (p i:ℝ) * bitSum p A (fun S => f (insert i S)) := by
  unfold bitSum
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun S hS => by
      rw [bitMass_insert_miss p hi (mem_powerset.mp hS), mul_assoc]
  · exact sum_congr rfl fun S _ => by rw [bitMass_insert_hit p hi, mul_assoc]

lemma bitMass_total (A : Finset ι) : ∑ S ∈ A.powerset, bitMass p A S = 1 := by
  have he : bitSum p A (fun _ => 1) = 1 := by
    induction A using Finset.induction_on with
    | empty => simp [bitSum,bitMass]
    | @insert i A hi ih =>
      rw [bitSum_insert p hi, ih]
      ring
  simpa [bitSum] using he

def bits (A : Finset ι) : FiniteLaw (Finset ι) where
  atoms := A.powerset
  mass := bitMass p A
  nonneg := fun _ _ => prod_nonneg fun i _ => by
    split
    · exact (p i).property.1
    · exact sub_nonneg.mpr (p i).property.2
  total := bitMass_total p A

@[simp] lemma bits_atoms {S : Finset ι} : S ∈ (bits p A).atoms ↔ S ⊆ A := mem_powerset

@[simp] lemma avg_bits_empty (f : Finset ι → ℝ) : (bits p ∅).avg f = f ∅ := by
  simp [FiniteLaw.avg,bits,bitMass]

lemma avg_bits_insert (hi : i ∉ A) (f : Finset ι → ℝ) :
    (bits p (insert i A)).avg f = (1 - (p i:ℝ)) * (bits p A).avg f +
      (p i:ℝ) * (bits p A).avg (fun S => f (insert i S)) :=
  bitSum_insert p hi f

lemma avg_bits_congr {q : Chances ι} (hp : ∀ i ∈ A, p i = q i)
    (f : Finset ι → ℝ) : (bits p A).avg f = (bits q A).avg f := by
  apply sum_congr rfl
  intro S _
  apply congrArg (· * f S)
  exact prod_congr rfl fun i hi => by rw [hp i hi]

/-- Splitting into independent disjoint regions, for any real-valued test. -/
theorem avg_bits_union (hd : Disjoint A B) (f : Finset ι → ℝ) :
    (bits p (A ∪ B)).avg f =
      (bits p A).avg (fun S => (bits p B).avg fun T => f (S ∪ T)) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i A hi ih =>
    have hB : i ∉ B := fun h => disjoint_left.mp hd (mem_insert_self _ _) h
    have hd' := hd.mono_left (subset_insert i A)
    rw [insert_union, avg_bits_insert p (by simp [hi,hB]), avg_bits_insert p hi, ih hd', ih hd']
    simp only [insert_union]

lemma avg_bits_split (hAB : A ⊆ B) (f : Finset ι → ℝ) :
    (bits p B).avg f =
      (bits p A).avg (fun S => (bits p (B \ A)).avg fun T => f (S ∪ T)) := by
  rw [← avg_bits_union p disjoint_sdiff_self_right, union_sdiff_of_subset hAB]

lemma avg_bits_restrict (hAB : A ⊆ B) (f : Finset ι → ℝ) :
    (bits p B).avg (fun S => f (S ∩ A)) = (bits p A).avg f := by
  rw [avg_bits_split p hAB]
  apply FiniteLaw.avg_congr
  intro S hS
  have hs := (bits_atoms p).mp hS
  apply Eq.trans _ ((bits p (B \ A)).avg_const (f S))
  apply FiniteLaw.avg_congr
  intro T hT
  have hd : Disjoint T A := disjoint_sdiff_self_left.mono_left ((bits_atoms p).mp hT)
  rw [union_inter_distrib_right,inter_eq_left.mpr hs,disjoint_iff_inter_eq_empty.mp hd,union_empty]

lemma avg_bits_independent (hd : Disjoint A B) (f g : Finset ι → ℝ) :
    (bits p (A ∪ B)).avg (fun S => f (S ∩ A) * g (S ∩ B)) =
      (bits p A).avg f * (bits p B).avg g := by
  rw [avg_bits_union p hd, ← FiniteLaw.avg_mul_const]
  apply FiniteLaw.avg_congr
  intro S hS
  rw [← FiniteLaw.avg_const_mul]
  apply FiniteLaw.avg_congr
  intro T hT
  have hs := (bits_atoms p).mp hS
  have ht := (bits_atoms p).mp hT
  rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr hs,
    inter_eq_left.mpr ht, disjoint_iff_inter_eq_empty.mp (hd.mono_left hs),
    disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left ht), empty_union, union_empty]

lemma avg_bits_independent_of_subset {C : Finset ι} (hd : Disjoint A B)
    (hs : A ∪ B ⊆ C) (f g : Finset ι → ℝ) :
    (bits p C).avg (fun S => f (S ∩ A) * g (S ∩ B)) =
      (bits p A).avg f * (bits p B).avg g := by
  rw [← avg_bits_independent p hd, ← avg_bits_restrict p hs]
  simp only [inter_assoc, inter_eq_right.mpr (show A ⊆ A ∪ B from subset_union_left),
    inter_eq_right.mpr (show B ⊆ A ∪ B from subset_union_right)]

def hit (i : ι) (S : Finset ι) : ℝ := if i ∈ S then 1 else 0

lemma hit_nonneg (i : ι) (S : Finset ι) : 0 ≤ hit i S := by
  unfold hit
  split <;> norm_num

lemma hit_le_one (i : ι) (S : Finset ι) : hit i S ≤ 1 := by
  unfold hit
  split <;> norm_num

@[simp] lemma hit_sq (i : ι) (S : Finset ι) : hit i S ^ 2 = hit i S := by
  unfold hit
  split <;> norm_num

lemma avg_hit (hi : i ∈ A) : (bits p A).avg (hit i) = p i := by
  have h := avg_bits_restrict p (singleton_subset_iff.mpr hi) (hit i)
  rw [show ({i} : Finset ι) = insert i ∅ from rfl, avg_bits_insert p (not_mem_empty _)] at h
  simpa [hit] using h

lemma avg_hit_mul (hi : i ∈ A) (f : Finset ι → ℝ) :
    (bits p A).avg (fun S => hit i S * f S) =
      (p i:ℝ) * (bits p (A.erase i)).avg (fun S => f (insert i S)) := by
  conv_lhs => rw [← insert_erase hi, avg_bits_insert p (not_mem_erase _ _)]
  have h₀ : (bits p (A.erase i)).avg (fun S => hit i S * f S) = 0 := by
    apply Eq.trans _ ((bits p (A.erase i)).avg_const 0)
    apply FiniteLaw.avg_congr
    intro S hS
    have hn : i ∉ S := fun h => not_mem_erase i A ((bits_atoms p).mp hS h)
    simp [hit,hn]
  rw [h₀]
  simp [hit]

lemma avg_hit_independent (hi : i ∈ A) (hB : B ⊆ A) (hn : i ∉ B) (f : Finset ι → ℝ) :
    (bits p A).avg (fun S => hit i S * f (S ∩ B)) = (p i:ℝ) * (bits p B).avg f := by
  rw [avg_hit_mul p hi]
  have hs : B ⊆ A.erase i := subset_erase.mpr ⟨hB,hn⟩
  rw [← avg_bits_restrict p hs f]
  simp [hn]

lemma avg_bits_empty_indicator (A : Finset ι) :
    (bits p A).avg (fun S => if S = ∅ then 1 else 0) =
      ∏ i ∈ A, (1 - (p i:ℝ)) := by
  simp [FiniteLaw.avg,bits,bitMass]

lemma avg_absence (hAB : A ⊆ B) :
    (bits p B).avg (fun S => if S ∩ A = ∅ then 1 else 0) =
      ∏ i ∈ A, (1 - (p i:ℝ)) :=
  (avg_bits_restrict p hAB (fun S => if S = ∅ then 1 else 0)).trans
    (avg_bits_empty_indicator p A)

lemma sum_hit {S : Finset ι} (hs : S ⊆ A) :
    (∑ i ∈ A, hit i S) = S.card := by
  rw [show (∑ i ∈ A, hit i S) = ∑ i ∈ A.filter (· ∈ S), (1:ℝ) from
    (sum_filter _ _).symm]
  have he : A.filter (· ∈ S) = S := by
    ext i
    simp only [mem_filter, and_iff_right_iff_imp]
    exact @hs i
  simp [he]

lemma avg_card (A : Finset ι) :
    (bits p A).avg (fun S => (S.card : ℝ)) = ∑ i ∈ A, (p i:ℝ) := by
  refine Eq.trans ((bits p A).avg_congr
    (Y := fun S => ∑ i ∈ A, hit i S) fun S hS => (sum_hit ((bits_atoms p).mp hS)).symm) ?_
  rw [FiniteLaw.avg_sum _ A hit]
  exact sum_congr rfl fun _ hi => avg_hit p hi

end
end FirstBatch.IV
