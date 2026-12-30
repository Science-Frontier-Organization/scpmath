import FirstBatch.IV.Entropy

/-! # A quantitative mean-log bound by changing short-edge probabilities -/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι : Type*} {A T : Finset ι} {p : Chances ι} {ε δ : ℝ}

def boost (hp : InteriorProb p) (hε : ε ∈ Set.Ico (0:ℝ) 1) : Chances ι :=
  fun i => ⟨p i + ε * bitVar p i,
    add_nonneg (p i).property.1 (mul_nonneg hε.1 (bitVar_nonneg p i)),
    by
      have h₁ := (hp i).2.le
      have h₂ := sub_nonneg.mpr h₁
      have h₃ : ε * (p i:ℝ) ≤ 1 := mul_le_one₀ hε.2.le (p i).property.1 h₁
      unfold bitVar
      rw [← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right h₃ h₂]⟩

lemma boost_bounds (hp : InteriorProb p) (hε : ε ∈ Set.Ico (0:ℝ) 1) (i : ι) :
    (p i:ℝ) ≤ boost hp hε i ∧ (boost hp hε i:ℝ) ≤ 2 * p i ∧ (boost hp hε i:ℝ) < 1 := by
  have hh := (hp i).1
  have hi := (hp i).2
  have h : ε * bitVar p i ≤ bitVar p i :=
    mul_le_of_le_one_left (bitVar_nonneg p i) hε.2.le
  have h' : 0 ≤ ε * bitVar p i := mul_nonneg hε.1 (bitVar_nonneg p i)
  change (p i:ℝ) ≤ p i + ε * bitVar p i ∧
    (p i:ℝ) + ε * bitVar p i ≤ 2 * p i ∧ (p i:ℝ) + ε * bitVar p i < 1
  have hv : bitVar p i ≤ p i := mul_le_of_le_one_right hh.le (by linarith)
  have hw : bitVar p i < 1-(p i:ℝ) := mul_lt_of_lt_one_left (by linarith) hi
  exact ⟨by linarith,by linarith,by linarith⟩

variable [DecidableEq ι]

lemma hybrid_close (hp : InteriorProb p) (hε : ε ∈ Set.Ico (0:ℝ) 1) (U : Finset ι) (i : ι) :
    (p i:ℝ) ≤ hybrid p (boost hp hε) U i ∧
      (hybrid p (boost hp hε) U i:ℝ) ≤ 2 * p i ∧
      (hybrid p (boost hp hε) U i:ℝ) < 1 := by
  unfold hybrid
  split
  · exact boost_bounds hp hε i
  · exact ⟨le_rfl,by linarith [(hp i).1],(hp i).2⟩

theorem mean_log_loss (hp : InteriorProb p) (hT : T ⊆ A)
    (hε : ε ∈ Set.Ico (0:ℝ) 1)
    (f : Finset ι → ℝ) (t : ℝ) (h : (bits p A).avg (fun S => Real.exp (f S)) ≤ Real.exp t)
    (hδ : ∀ q : Chances ι, (∀ j, (p j:ℝ) ≤ q j ∧ (q j:ℝ) ≤ 2 * p j) →
      ∀ i ∈ T, δ ≤ influence q A f i) :
    (bits p A).avg f + (ε*δ - ε^2) * (∑ i ∈ T, bitVar p i) ≤ t := by
  let q := boost hp hε
  let r := hybrid p q T
  have hr : InteriorProb r := fun i =>
    ⟨(hp i).1.trans_le (hybrid_close hp hε T i).1,(hybrid_close hp hε T i).2.2⟩
  have h₁ := tilt_lower p (q := q) hT f
    (fun i _ => (boost_bounds hp hε i).1)
    (fun U _ => hδ (hybrid p q U) fun j =>
      ⟨(hybrid_close hp hε U j).1,(hybrid_close hp hε U j).2.1⟩)
  have h₂ : ∑ i ∈ T, ((q i:ℝ) - p i) = ε * ∑ i ∈ T, bitVar p i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    exact add_sub_cancel_left (p i:ℝ) _
  have h₃ : ∑ i ∈ A, entropy p r i ≤ ε^2 * ∑ i ∈ T, bitVar p i := by
    rw [mul_sum,← sum_subset hT (f := entropy p r) (by
      intro i _ hi
      have hri : r i = p i := if_neg hi
      unfold entropy
      rw [hri,div_self (hp i).1.ne',div_self (sub_pos.mpr (hp i).2).ne']
      simp)]
    apply sum_le_sum
    intro i hi
    exact entropy_bump hp hr (by rw [show r i = q i from if_pos hi]; rfl)
  rw [h₂] at h₁
  have h₄ := entropy_bound hp hr f t h
  change _ ≤ (bits r A).avg f - _ at h₁
  linarith

end
end FirstBatch.IV
