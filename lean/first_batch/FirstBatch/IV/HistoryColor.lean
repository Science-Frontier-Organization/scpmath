import FirstBatch.IV.Intervals
import Mathlib.Data.Fintype.Powerset

namespace FirstBatch.IV.Checks
open Finset

/-! The endpoint-colouring calculation in Appendix B.1 and (C.10).
A colouring is its subset R of red labels. The ordered-pair formula
allows arbitrary natural weights, including repeated common cells. -/

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {i j : ι}

lemma two_colors (hi : i ∈ A) (hj : j ∈ A) (ne : j ≠ i) :
    4 * (A.powerset.filter (fun R => i ∈ R ∧ j ∉ R)).card = 2 ^ A.card := by
  have e : (A.powerset.filter (fun R => i ∈ R ∧ j ∉ R)).card =
      ((A.erase i).erase j).powerset.card := by
    refine card_bij (fun R _ => R.erase i) ?_ ?_ ?_
    · intro R hR
      simp only [mem_filter,mem_powerset] at hR
      apply mem_powerset.mpr
      intro x hx
      obtain ⟨a,b⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun eq => hR.2.2 (eq ▸ b),mem_erase.mpr ⟨a,hR.1 b⟩⟩
    · intro R hR S hS e
      have h := congrArg (insert i) e
      rwa [insert_erase (mem_filter.mp hR).2.1,insert_erase (mem_filter.mp hS).2.1] at h
    · intro T hT
      have sub := mem_powerset.mp hT
      have ni : i ∉ T := fun h => not_mem_erase i A (mem_of_mem_erase (sub h))
      have nj : j ∉ T := fun h => not_mem_erase j (A.erase i) (sub h)
      have st : T ⊆ A := sub.trans ((erase_subset _ _).trans (erase_subset _ _))
      exact ⟨insert i T,mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi st),
        mem_insert_self ..,by simp [ne,nj]⟩,erase_insert ni⟩
  have h : j ∈ A.erase i := mem_erase.mpr ⟨ne,hj⟩
  have u := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
  have v := card_pos.mpr (show (A.erase i).Nonempty from ⟨j,h⟩)
  rw [card_erase_of_mem hi] at v
  rw [e,card_powerset,card_erase_of_mem h,card_erase_of_mem hi,
    show 4 = 2^2 by decide,←pow_add,show 2+(A.card-1-1)=A.card by omega]

theorem color_average (A : Finset ι) (w : ι → ι → ℕ) :
    4 * (∑ R ∈ A.powerset, ∑ i ∈ R, ∑ j ∈ A \ R, w i j) =
      2 ^ A.card * ∑ i ∈ A, ∑ j ∈ A.erase i, w i j := by
  have term (R : Finset ι) (hR : R ∈ A.powerset) :
      (∑ i ∈ R, ∑ j ∈ A \ R, w i j) =
      ∑ i ∈ A, ∑ j ∈ A.erase i, if i ∈ R ∧ j ∉ R then w i j else 0 := by
    have he : A.filter (· ∈ R) = R := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hR)]
    rw [show (∑ i ∈ R, ∑ j ∈ A \ R, w i j) =
      ∑ i ∈ A.filter (· ∈ R), ∑ j ∈ A \ R, w i j by rw [he],sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ R
    · have eq : A \ R = (A.erase i).filter (· ∉ R) := by
        ext j
        simp only [mem_sdiff,mem_filter,mem_erase]
        exact ⟨fun a => ⟨⟨fun e => a.2 (e.symm ▸ h),a.1⟩,a.2⟩,fun a => ⟨a.1.2,a.2⟩⟩
      simp only [h,true_and,if_true,eq,sum_filter]
    · simp [h]
  rw [sum_congr rfl term,sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  obtain ⟨ne,inA⟩ := mem_erase.mp hj
  rw [←sum_filter,sum_const,smul_eq_mul,←mul_assoc,two_colors hi inA ne]

#print axioms color_average
end FirstBatch.IV.Checks
