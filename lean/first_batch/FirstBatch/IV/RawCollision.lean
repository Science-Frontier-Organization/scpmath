import FirstBatch.IV.MergeSlots

/-! # Repeated short choices within a pointer row

Discard all raw occupied boxes in any row having two or more of them.
The expected number of occupied boxes in row `i` is at most `b qᵢ`.
The incidence estimate therefore charges only the sum of squared short
rates. This step handles repeated copies even when their targets agree.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Slot
noncomputable section

variable {b n : ℕ} {R : ℝ} {P : FiniteLaw (State b)}

def rowEnd (e : Label b) : Finset ℕ := {e.1.1+1}
def repeated (n : ℕ) (R : ℝ) (x : State b) := damaged (touch rowEnd) (raw n R x)

lemma rowEnd_subset (e : Label b) (he : e ∈ bank b n R) :
    rowEnd e ⊆ Icc 1 n := by
  have h := (mem_short.mp (key_mem he)).2.1
  exact singleton_subset_iff.mpr (mem_Icc.mpr ⟨Nat.succ_pos _,h⟩)

lemma row_intensity (b n : ℕ) (R : ℝ) {i : ℕ} (_hi : i ∈ Icc 1 n) :
    intensity rowEnd (rawProb b) (bank b n R) i ≤ (b:ℝ) * shortRate b i R := by
  let B := (bank b n R).filter (fun e => i ∈ rowEnd e)
  let f (z : Fin b × ℕ) : Label b := ((i-1,z.1),z.2)
  have he : B ⊆ (univ ×ˢ admissible b i R).image f := by
    rintro ⟨⟨k,l⟩,j⟩ h
    simp only [B,mem_filter,mem_bank,rowEnd,mem_singleton] at h
    refine mem_image.mpr ⟨(l,j),mem_product.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [h.2]
      exact h.1.2
    · simp [f,h.2]
  have hc := (card_le_card he).trans card_image_le
  rw [card_product,card_univ,Fintype.card_fin] at hc
  rw [intensity,← sum_filter]
  calc
    _ ≤ ∑ _e ∈ B, 1/(i:ℝ) := by
      apply sum_le_sum
      intro e he
      have hi' := mem_singleton.mp (mem_filter.mp he).2
      rw [hi',Nat.cast_add,Nat.cast_one]
      exact occupiedProb_le (show 0 ≤ rawRate e by unfold rawRate; positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,shortRate,← mul_one_div (↑(admissible b i R).card:ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma row_intensity_sq (hb : 0 < b) (n : ℕ) (hR : 0 ≤ R) :
    ∑ i ∈ Icc 1 n, (intensity rowEnd (rawProb b) (bank b n R) i)^2 ≤
      (b:ℝ) * (R^2 * (1+Real.log (n+1))) := by
  calc
    _ ≤ ∑ i ∈ Icc 1 n, ((b:ℝ) * shortRate b i R)^2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (intensity_nonneg _ _ _ _) (row_intensity _ _ _ hi) _
    _ = (b:ℝ)^2 * ∑ i ∈ Icc 1 n, (shortRate b i R)^2 := by simp [mul_pow,mul_sum]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (shortRate_total_le hb n hR)
        (sq_nonneg (b:ℝ))).trans ?_
      exact le_of_eq (by field_simp; ring)

def repeatBound (k b n : ℕ) (R : ℝ) : ℝ :=
  ((b:ℝ) * (R^2 * (1+Real.log (n+1))) + 4*k*(2*b) + 4*(k:ℝ)^2)^k

theorem repeated_moment (h : Coupled b n R P) (hb : 0 < b) (hR : 0 ≤ R) (k : ℕ) :
    P.avg (fun x => ((repeated n R x).card:ℝ)^k) ≤ repeatBound k b n R := by
  have hi (i : ℕ) (hi : i ∈ Icc 1 n) :
      intensity rowEnd (rawProb b) (bank b n R) i ≤ b :=
    (row_intensity _ _ _ hi).trans
      (mul_le_of_le_one_right (by positivity) (shortRate_le_one _ _ _))
  have h₁ := endpoint_moment rowEnd (rawProb b) (bank b n R) rowEnd_subset
    (fun e _ => by simp [rowEnd]) (by positivity) hi (row_intensity_sq hb n hR) k
  refine le_trans ?_ h₁
  rw [← raw_law h]
  exact P.avg_mono fun x _ => pow_le_pow_left₀ (by positivity) (damaged_le _ _) k

lemma same_row_repeat {a c : Label b} {x : State b} (ha : a ∈ raw n R x) (hc : c ∈ raw n R x)
    (he : a.1.1 = c.1.1) (hne : a ≠ c) : a ∈ repeated n R x :=
  mem_damaged.mpr ⟨ha,c,hc,hne,a.1.1+1,mem_singleton_self _,by simp [rowEnd,he]⟩

end
end FirstBatch.IV.Slot
