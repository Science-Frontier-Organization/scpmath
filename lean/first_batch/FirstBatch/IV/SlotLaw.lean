import FirstBatch.IV.FiniteProduct
import FirstBatch.IV.BoxLaw
import Mathlib.Algebra.BigOperators.Field

/-! # Law of a single short pointer slot

Write `A ⊆ range i` for the set of short predecessors. We first draw
independent occupation bits of intensity `1/i` on `A`. A singleton is
always used as the pointer. Outside the singleton event the pointer is
drawn from the residual distribution. Its full marginal is exactly
uniform on `range i`, even at rate one.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Slot
noncomputable section

abbrev Draw := Finset ℕ × ℕ

variable {i j : ℕ} {A : Finset ℕ}

def chance (i : ℕ) : Chances ℕ := fun _ => occupiedProb (1/(i:ℝ))
def occ (i : ℕ) (A : Finset ℕ) := bits (chance i) A
def rate (i : ℕ) (A : Finset ℕ) := (A.card:ℝ)/i
def single (i : ℕ) (A : Finset ℕ) (j : ℕ) :=
  (occ i A).avg (fun S => if S = {j} then 1 else 0)
def remaining (i : ℕ) (A : Finset ℕ) :=
  (occ i A).avg (fun S => if S.card = 1 then 0 else 1)

lemma rate_nonneg (i : ℕ) (A : Finset ℕ) : 0 ≤ rate i A := by unfold rate; positivity

lemma rate_le (hi : 0 < i) (hA : A ⊆ range i) : rate i A ≤ 1 := by
  rw [rate,div_le_one (by positivity)]
  have h := card_le_card hA
  rw [card_range] at h
  exact_mod_cast h

lemma sum_chance (i : ℕ) (A : Finset ℕ) : ∑ j ∈ A, (chance i j:ℝ) ≤ rate i A := by
  rw [rate,← mul_one_div,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => occupiedProb_le (by positivity)

lemma empty_chance (i : ℕ) (A : Finset ℕ) :
    (occ i A).avg (fun S => if S = ∅ then 1 else 0) = Real.exp (-rate i A) := by
  rw [occ,avg_bits_empty_indicator,← Real.exp_log (Real.exp_pos (-rate i A))]
  simp only [chance,occupiedProb_eq (by positivity : 0 ≤ 1/(i:ℝ)),sub_sub_cancel]
  rw [← Real.exp_sum,sum_const,nsmul_eq_mul,Real.log_exp,rate]
  congr 1
  ring

lemma remaining_pos (i : ℕ) (A : Finset ℕ) : 0 < remaining i A := by
  refine lt_of_lt_of_le (Real.exp_pos (-rate i A)) ?_
  rw [← empty_chance]
  apply FiniteLaw.avg_mono
  intro S _
  by_cases h : S = ∅
  · simp [h]
  · simp [h]; split <;> norm_num

lemma single_off (i : ℕ) (hj : j ∉ A) : single i A j = 0 := by
  refine Eq.trans ?_ ((occ i A).avg_const 0)
  apply FiniteLaw.avg_congr
  intro S hs
  have h : S ≠ {j} := by
    rintro rfl
    exact hj ((bits_atoms _).mp hs (mem_singleton_self j))
  simp [h]

lemma single_eq (i : ℕ) (hj : j ∈ A) :
    single i A j = (chance i j:ℝ) * Real.exp (-rate i (A.erase j)) := by
  have he : single i A j =
      (bits (chance i) A).avg (fun S => hit j S * (if S = {j} then 1 else 0)) := by
    apply FiniteLaw.avg_congr
    intro S _
    by_cases h : S = {j} <;> simp [hit,h]
  rw [he,avg_hit_mul _ hj,← empty_chance]
  apply congrArg ((chance i j:ℝ) * ·)
  apply FiniteLaw.avg_congr
  intro S hS
  have hn : j ∉ S := fun h => not_mem_erase _ _ ((bits_atoms _).mp hS h)
  have h : insert j S = {j} ↔ S = ∅ := by
    refine ⟨fun he => ?_,by rintro rfl; simp⟩
    apply eq_empty_of_forall_not_mem
    intro k hk
    have he' : k ∈ insert j S := mem_insert_of_mem hk
    rw [he,mem_singleton] at he'
    exact hn (he' ▸ hk)
  simp [h]

lemma single_le (i j : ℕ) (A : Finset ℕ) : single i A j ≤ 1/(i:ℝ) := by
  by_cases h : j ∈ A
  · rw [single_eq i h]
    refine le_trans (mul_le_of_le_one_right (chance i j).property.1 ?_)
      (occupiedProb_le (by positivity))
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rate_nonneg _ _))
  · rw [single_off i h]
    positivity

lemma single_ge (i : ℕ) (hj : j ∈ A) : (1-rate i A) / i ≤ single i A j := by
  have h : rate i A = rate i (A.erase j) + 1/i := by
    unfold rate
    rw [← add_div,← Nat.cast_one (R := ℝ),← Nat.cast_add,card_erase_add_one hj]
  rw [single_eq i hj,chance,occupiedProb_eq (by positivity)]
  have he := Real.add_one_le_exp (1/(i:ℝ))
  calc
    _ ≤ Real.exp (-rate i A) / i := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [Real.add_one_le_exp (-rate i A)]
    _ ≤ (Real.exp (1/i)-1) * Real.exp (-rate i A) := by
      rw [← mul_one_div,mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by
      rw [sub_mul,one_mul,← Real.exp_add,sub_mul,one_mul,← Real.exp_add]
      rw [show 1/(i:ℝ) + -rate i A = -rate i (A.erase j) by linarith,
        show -(1/(i:ℝ)) + -rate i (A.erase j) = -rate i A by linarith]

lemma sum_single {B : Finset ℕ} (i : ℕ) (hB : A ⊆ B) :
    ∑ j ∈ B, single i A j = 1 - remaining i A := by
  unfold single remaining
  rw [← FiniteLaw.avg_sum (occ i A) B (fun j S => if S = {j} then 1 else 0),
    ← (occ i A).avg_const 1,← FiniteLaw.avg_sub]
  apply FiniteLaw.avg_congr
  intro S hS
  by_cases h : S.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp h
    have hj := hB ((bits_atoms _).mp hS (mem_singleton_self j))
    simp [hj]
  · have he (j : ℕ) : S ≠ {j} := by rintro rfl; simp at h
    simp [h,he]

def residual (hi : 0 < i) (hA : A ⊆ range i) : FiniteLaw ℕ where
  atoms := range i
  mass j := (1/(i:ℝ) - single i A j) / remaining i A
  nonneg j _ := div_nonneg (sub_nonneg.mpr (single_le _ _ _)) (remaining_pos _ _).le
  total := by
    rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,sum_single i hA,
      mul_one_div,div_self (by positivity),sub_sub_cancel,div_self (remaining_pos _ _).ne']

def draw (hi : 0 < i) (hA : A ⊆ range i) : FiniteLaw Draw :=
  (occ i A).pair (residual hi hA)

def pick (x : Draw) : ℕ :=
  if h : x.1.card = 1 then (card_eq_one.mp h).choose else x.2

lemma pick_single {x : Draw} (h : x.1.card = 1) : x.1 = {pick x} := by
  rw [pick,dif_pos h]
  exact (card_eq_one.mp h).choose_spec

lemma pick_mem {hi : 0 < i} {hA : A ⊆ range i} {x : Draw} (hx : x ∈ (draw hi hA).atoms) :
    pick x ∈ range i := by
  obtain ⟨hs,ht⟩ := (FiniteLaw.mem_pair _ _).mp hx
  by_cases h : x.1.card = 1
  · exact hA ((bits_atoms _).mp hs (by rw [pick_single h]; exact mem_singleton_self _))
  · rw [pick,dif_neg h]
    exact ht

lemma pick_indicator (x : Draw) (j : ℕ) :
    (if pick x = j then (1:ℝ) else 0) = (if x.1 = {j} then 1 else 0) +
      (if x.1.card = 1 then 0 else 1) * (if x.2 = j then 1 else 0) := by
  by_cases h : x.1.card = 1
  · have he : x.1 = {j} ↔ pick x = j := by rw [pick_single h]; simp
    simp [he,h]
  · have hn : x.1 ≠ {j} := fun he => h (by rw [he]; simp)
    simp [pick,h,hn]

theorem pick_uniform (hi : 0 < i) (hA : A ⊆ range i) (hj : j ∈ range i) :
    (draw hi hA).avg (fun x => if pick x = j then 1 else 0) = 1/(i:ℝ) := by
  simp_rw [pick_indicator]
  rw [draw,FiniteLaw.avg_add,FiniteLaw.avg_pair_fst (occ i A) _ (fun S => if S = {j} then 1 else 0),
    FiniteLaw.avg_pair_mul (occ i A) (residual hi hA) (fun S => if S.card = 1 then 0 else 1)
      (fun a => if a = j then 1 else 0)]
  have he : (residual hi hA).avg (fun a => if a = j then 1 else 0) =
      (1/(i:ℝ) - single i A j) / remaining i A := by
    simp [residual,FiniteLaw.avg,mul_ite,hj]
  rw [he]
  change single i A j + remaining i A * _ = _
  rw [mul_div_cancel₀ _ (remaining_pos _ _).ne']
  ring

end
end FirstBatch.IV.Slot
