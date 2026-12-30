import FirstBatch.I.Freeze
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FirstBatch.I.Freeze
open Phase6B Phase6B.Semantic Phase6B.Mix Phase6B.Eight Phase6B.Segments
open Phase6B.Windows Phase6B.Seeds Phase6B.Triangle Phase6B.Frequency Phase6B.Volume
open Phase6B.Boolean Phase6B.Explicit Phase7B
noncomputable section

open Finset

variable {m K b : ℕ} {R : Finset (Fin m)}

def pad (R : Finset (Fin m)) : Finset (Fin m) :=
  ((Rᶜ.sort (· ≤ ·)).take ((m - R.card) % block)).toFinset

def fixed (R : Finset (Fin m)) := R ∪ pad R

theorem disjoint (R : Finset (Fin m)) : Disjoint R (pad R) := by
  rw [Finset.disjoint_left]
  intro i hi h
  exact (Finset.mem_compl.mp ((Finset.mem_sort (· ≤ ·)).mp
    (List.mem_of_mem_take (List.mem_toFinset.mp h)))) hi

theorem pad_size (R : Finset (Fin m)) : (pad R).card = (m - R.card) % block := by
  unfold pad
  rw [List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
    List.length_take,Finset.length_sort,Finset.card_compl,Fintype.card_fin,
    min_eq_left (Nat.mod_le ..)]

def chunks (R : Finset (Fin m)) := (m - R.card) / block

theorem padded (R : Finset (Fin m)) :
    (fixed R).card = R.card + (m-R.card)%block ∧
    (fixed R).card + block * chunks R = m := by
  have h : R.card ≤ m := by simpa using R.card_le_univ
  rw [fixed,card_union_of_disjoint (disjoint R),pad_size]
  unfold chunks
  have := Nat.div_add_mod (m-R.card) block
  omega

theorem left_size (s : Finset (Fin m)) : Fintype.card (Left s) = m - s.card := by
  rw [Fintype.card_subtype_compl (fun i => i ∈ s),Fintype.card_fin,Fintype.card_coe]

theorem free_size (R : Finset (Fin m)) :
    Fintype.card (Left (fixed R)) = block * chunks R := by
  rw [left_size]
  have := (padded R).2
  omega

theorem lower_chunks {u : ℕ} {R : Finset (Fin (width u))} (hu : 2 ≤ u)
    (small : R.card ≤ 8*u) :
    64*u-8*u/block-1 ≤ chunks R ∧ 63*u ≤ chunks R ∧ 125 ≤ chunks R ∧ side ≤ 2^(Volume.gap*chunks R) := by
  have h := (padded R).2
  rw [(padded R).1] at h
  have p := Nat.mod_lt (width u-R.card) (by decide : 0 < block)
  have d := Nat.div_add_mod (8*u) block
  have r := Nat.mod_lt (8*u) (by decide : 0 < block)
  have k : 64*u-8*u/block-1 ≤ chunks R ∧ 63*u ≤ chunks R ∧ 125 ≤ chunks R := by
    unfold width block at *
    omega
  refine ⟨k.1,k.2.1,k.2.2,Nat.pow_le_pow_right (by decide : 0 < 2) ?_⟩
  unfold Volume.gap
  omega

def records (m K : ℕ) : Finset (Finset (Fin m)) :=
  (range (K+1)).biUnion fun k => powersetCard k univ

theorem mem_records : R ∈ records m K ↔ R.card ≤ K := by
  simp [records,mem_powersetCard,Nat.lt_succ_iff]

theorem record_count (m K : ℕ) : (records m K).card ≤ volume m K := by
  unfold records
  rw [binomial_volume]
  refine card_biUnion_le.trans ?_
  simp [card_powersetCard]

theorem values (s : Finset (Fin m)) : Fintype.card (Word s) = 2^s.card := by
  simp [Word,Fintype.card_fun]

theorem all_records {u : ℕ}
    (bound : volume (width u) K * 2^K ≤ 2^(8*u)) :
    (∑ R ∈ records (width u) K, Fintype.card (Word (fixed R))) ≤ 2^(8*u+block) := by
  have h : ∀ R ∈ records (width u) K, Fintype.card (Word (fixed R)) ≤ 2^(K+block) := by
    intro R hR
    rw [values,(padded R).1]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (mem_records.mp hR) (Nat.mod_lt _ (by decide : 0 < block)).le)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,smul_eq_mul,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (record_count ..)).trans bound)

#print axioms free_size
#print axioms lower_chunks
#print axioms all_records
end
end FirstBatch.I.Freeze
