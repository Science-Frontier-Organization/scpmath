import FirstBatch.IV.WindowMass

/-! # A single measurable majorant for all long-interval removal costs -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b n m k : ℕ} {hb : 0 < b}
    {z : Sample b × Ω} {R : ℝ} {D : Finset (ℕ × Fin b)} {E : Cloud}

def discount (b : ℕ) (R : ℝ) := Real.exp (-(R/(64*height b)))

lemma discount_pos (b : ℕ) (R : ℝ) : 0 < discount b R := Real.exp_pos _

lemma discount_sq (b : ℕ) (R : ℝ) :
    discount b R ^ 2 = Real.exp (-(R/(32*height b))) := by
  rw [discount,sq,← Real.exp_add]
  congr 1
  ring_nf

lemma witness_rate (hb : 0 < b) (hR : 16*height b ≤ R) :
    (1/2:ℝ)^depth b R ≤ (1/2:ℝ)^(R/(16*height b)) :=
  (Real.rpow_natCast _ _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (depth_lower hb hR))

lemma small_weight (hb : 0 < b) (hR : 16*height b ≤ R) :
    (1/2:ℝ)^depth b R ≤ discount b R := by
  have h : (1/2:ℝ) ≤ Real.exp (-(1/4)) := by linarith [Real.add_one_le_exp (-(1/4))]
  refine (pow_le_pow_left₀ (by norm_num) h (depth b R)).trans ?_
  rw [← Real.exp_nat_mul,discount,Real.exp_le_exp]
  have he : R / (64*height b) = (R / (16*height b))/4 := by rw [div_div]; ring_nf
  rw [he]
  linarith [depth_lower hb hR]

def weight (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (R : ℝ) (z : Sample b × Ω) :=
  if z ∈ good hb A n R then (1/2:ℝ)^depth b R else 1

def charge (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (R : ℝ) (z : Sample b × Ω) :=
  mass A b n z * weight hb A n R z

lemma weight_pos (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (R : ℝ) (z) :
    0 < weight hb A n R z := by unfold weight; split <;> positivity

lemma weight_le (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (R : ℝ) (z) :
    weight hb A n R z ≤ 1 := by
  unfold weight
  split
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact le_rfl

lemma charge_nonneg (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (R : ℝ) (z) :
    0 ≤ charge hb A n R z :=
  mul_nonneg (mass_nonneg _ _ _ _) (weight_pos _ _ _ _ _).le

lemma charge_le (hb : 0 < b) (A : ℕ → Ω → Cloud) (n : ℕ) (R : ℝ) (z) :
    charge hb A n R z ≤ mass A b n z :=
  mul_le_of_le_one_right (mass_nonneg _ _ _ _) (weight_le _ _ _ _ _)

lemma combined_loss (hb : 0 < b) (hc : coherent A z.2) (hm : m ≤ n)
    (hd : D ⊆ slots b m) (hL : ∀ s ∈ D, discLong z.1 R s)
    (he : E ⊆ cloudPrefix A b m z.2) (hM : ∀ x ∈ E, cloudLong b R x) :
    loss (sep (pointerArc (history z.1))) (slots b m) D +
      loss pairwiseFit (cloudPrefix A b m z.2) E ≤
      ((D.card:ℝ) + E.card) * weight hb A n R z := by
  rw [add_mul,weight]
  split
  · rename_i hz
    exact add_le_add (disc_delete hz hm hd hL) (cloud_delete hz hc hm he hM)
  · rw [mul_one,mul_one]
    exact add_le_add (loss_le (sep_symm _) hd) (loss_le fit_symm he)

theorem all_deletions (hb : 0 < b) (hc : coherent A z.2) (hm : m ≤ n)
    (hd : D ⊆ slots b m) (hL : ∀ s ∈ D, discLong z.1 R s)
    (he : E ⊆ cloudPrefix A b m z.2) (hM : ∀ x ∈ E, cloudLong b R x) :
    loss (sep (pointerArc (history z.1))) (slots b m) D +
      loss pairwiseFit (cloudPrefix A b m z.2) E ≤ charge hb A n R z := by
  refine (combined_loss hb hc hm hd hL he hM).trans
    (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (weight_pos _ _ _ _ _).le)
  · have hu := card_le_card hd
    rw [card_slots] at hu
    exact_mod_cast hu.trans (Nat.mul_le_mul_right b hm)
  · exact_mod_cast card_le_card (he.trans (cloudPrefix_mono hc b hm))

variable [MeasurableSpace Ω] {P : Measure Ω}

lemma charge_measurable (p : Process P A volume) (hb : 0 < b) (n : ℕ) (R : ℝ) :
    Measurable (charge hb A n R) :=
  (mass_measurable p b n).mul
    (Measurable.ite (good_measurable p hb n R) measurable_const measurable_const)

end
end FirstBatch.IV.Windows
