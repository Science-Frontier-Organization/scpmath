import FirstBatch.IV.Grid
import Mathlib.Algebra.BigOperators.Intervals

/-! # Uniform decay of expected reciprocal counts

No spatial homogeneity is needed here. Two consecutive blocks of `M`
cells contain a rectangle of area one. Its probability of being empty is
at most `exp (-1)`. This gives a contraction on intervals of length
`2*M` and summable one-sided discounts, uniform in lattice spacing.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable {M l u r : ℕ} {p : Chances Edge}

def base (M : ℕ) : Chances Edge := fun _ => occupiedProb (1/(M:ℝ)^2)

/-- Lower and upper intensity bounds, including the short-edge tilt. -/
structure Regular (M : ℕ) (p : Chances Edge) : Prop where
  pos : 0 < M
  lower : ∀ i, (base M i:ℝ) ≤ (p i:ℝ)
  upper : ∀ i, (p i:ℝ) ≤ 2/(M:ℝ)^2

lemma base_regular (hM : 0 < M) : Regular M (base M) := by
  refine ⟨hM,fun _ => le_rfl,fun i => ?_⟩
  unfold base
  refine (occupiedProb_le (by positivity)).trans ?_
  gcongr
  norm_num

def discount (p : Chances Edge) (l r : ℕ) := (bits p (window l r)).avg G

lemma discount_nonneg (p : Chances Edge) (l r : ℕ) : 0 ≤ discount p l r :=
  FiniteLaw.avg_nonneg _ fun _ _ => (G_pos _).le

lemma discount_le_one (p : Chances Edge) (l r : ℕ) : discount p l r ≤ 1 :=
  FiniteLaw.avg_le _ fun _ _ => G_le_one _

lemma discount_submul (p : Chances Edge) (hul : l ≤ u) (hur : u ≤ r) :
    discount p l r ≤ discount p l u * discount p u r := by
  have h : window l u ∪ window u r ⊆ window l r :=
    union_subset (window_mono le_rfl hur) (window_mono hul le_rfl)
  unfold discount
  rw [← avg_bits_independent_of_subset p (window_disjoint le_rfl) h]
  exact FiniteLaw.avg_mono _ fun S hS => G_submul ((bits_atoms p).mp hS) u

lemma two_le_Z {S : Config} (h : S ≠ ∅) : 2 ≤ Z S := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  have h' : countPacks (sep arc) {i} = 2 := by
    rw [countPacks_pairwise (by simp)]
    simp
  have h'' := countPacks_mono (sep arc) (singleton_subset_iff.mpr hi)
  rw [h'] at h''
  unfold Z
  exact_mod_cast h''

lemma G_empty (S : Config) : G S ≤ (1 + (if S = ∅ then 1 else 0)) * (1/2:ℝ) := by
  by_cases h : S = ∅
  · rw [if_pos h]
    linarith [G_le_one S]
  · rw [if_neg h,add_zero,one_mul]
    exact one_div_le_one_div_of_le (by norm_num) (two_le_Z h)

lemma rectangle_card (M l : ℕ) :
    M^2 ≤ (window l (l+2*M)).card := by
  have h := card_le_card (bridge_subset l (l+M) (l+2*M))
  rw [bridge,card_product,Nat.card_Ico,Nat.card_Ico,
    show l+2*M - (l+M) = M by omega,show l+M-l = M by omega,← sq] at h
  exact h

lemma empty_le_half (hp : Regular M p) (l : ℕ) :
    (bits p (window l (l+2*M))).avg (fun S => if S = ∅ then 1 else 0) ≤ 1/2 := by
  let A := window l (l+2*M)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hp.pos
  rw [avg_bits_empty_indicator]
  calc
    _ ≤ ∏ _i ∈ A, Real.exp (-(1/(M:ℝ)^2)) := by
      refine prod_le_prod (fun i _ => sub_nonneg.mpr (p i).property.2) fun i _ => ?_
      have h := hp.lower i
      rw [base,occupiedProb_eq (by positivity)] at h
      linarith
    _ ≤ Real.exp (-1) := by
      rw [← Real.exp_sum,sum_const,nsmul_eq_mul,Real.exp_le_exp]
      have h : (M:ℝ)^2 ≤ A.card := by exact_mod_cast rectangle_card M l
      field_simp
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    _ ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Real.add_one_le_exp 1]

lemma discount_block (hp : Regular M p) (l : ℕ) :
    discount p l (l+2*M) ≤ 3/4 := by
  unfold discount
  refine (FiniteLaw.avg_mono _ fun S _ => G_empty S).trans ?_
  rw [FiniteLaw.avg_mul_const,FiniteLaw.avg_add,FiniteLaw.avg_const]
  linarith [empty_le_half hp l]

lemma sum_short {f : ℕ → ℝ} (hf : ∀ i, f i ≤ 1) (h : r ≤ l + 2*M) :
    ∑ i ∈ Ico l r, f i ≤ 2*M := by
  calc
    _ ≤ ∑ _i ∈ Ico l r, (1:ℝ) := sum_le_sum fun i _ => hf i
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
      exact_mod_cast (show r-l ≤ 2*M by omega)

lemma left_discount_sum (hp : Regular M p) (l r : ℕ) :
    ∑ i ∈ Ico l r, discount p i r ≤ 8*M := by
  by_cases hr : r ≤ l + 2*M
  · linarith [sum_short (fun i => discount_le_one p i r) hr, Nat.cast_nonneg (α := ℝ) M]
  let k := r - 2*M
  have h₁ : l ≤ k := by omega
  have h₂ : k + 2*M = r := by omega
  have h₃ : k ≤ r := by omega
  have hk : discount p k r ≤ 3/4 := h₂ ▸ discount_block hp k
  rw [← sum_Ico_consecutive _ h₁ h₃]
  have h' : ∑ i ∈ Ico l k, discount p i r ≤ (8*M:ℝ) * (3/4) := by
    calc
      _ ≤ ∑ i ∈ Ico l k, discount p i k * (3/4) := by
        refine sum_le_sum fun i hi => ?_
        exact (discount_submul p (mem_Ico.mp hi).2.le h₃).trans
          (mul_le_mul_of_nonneg_left hk (discount_nonneg _ _ _))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (left_discount_sum hp l k) (by norm_num)
  linarith [sum_short (fun i => discount_le_one p i r) h₂.ge]
termination_by r-l
decreasing_by have := hp.pos; omega

lemma right_discount_sum (hp : Regular M p) (l r : ℕ) :
    ∑ j ∈ Ico l r, discount p l (j+1) ≤ 8*M := by
  by_cases hr : r ≤ l + 2*M
  · linarith [sum_short (fun i => discount_le_one p l (i+1)) hr, Nat.cast_nonneg (α := ℝ) M]
  let k := l + 2*M
  have h₁ : l ≤ k := by omega
  have h₂ : k ≤ r := by omega
  rw [← sum_Ico_consecutive _ h₁ h₂]
  have h' : ∑ j ∈ Ico k r, discount p l (j+1) ≤ (3/4:ℝ) * (8*M) := by
    calc
      _ ≤ ∑ j ∈ Ico k r, (3/4) * discount p k (j+1) := by
        refine sum_le_sum fun j hj => ?_
        exact (discount_submul p h₁ ((mem_Ico.mp hj).1.trans (Nat.le_succ j))).trans
          (mul_le_mul_of_nonneg_right (discount_block hp l) (discount_nonneg _ _ _))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (right_discount_sum hp k r) (by norm_num)
  linarith [sum_short (fun i => discount_le_one p l (i+1)) (show k ≤ l+2*M from le_rfl)]
termination_by r-l
decreasing_by have := hp.pos; omega

end
end FirstBatch.IV.Grid
