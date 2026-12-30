import FirstBatch.III.Cover
import FirstBatch.III.Scale
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The asymptotic covering theorem needed in section 4.4

This proves the binary radius-one result used from Kabatiansky and
Panchenko [6]. Only finite fields of order 3^k are needed for the outer
alphabet. The dimensions and the binary alphabet are chosen in Scale. -/

noncomputable section
open Filter Topology Asymptotics
namespace FirstBatch.III

namespace Cover

theorem eventual_bound {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, (gamma n : ℝ) * n < b * 2^n := by
  obtain ⟨k,m,hk,hm,hn⟩ := lengths hb
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fintype (GaloisField 3 k) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField 3 k) = 3^k := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 3 k hk.ne']
  filter_upwards [hn] with n h
  obtain ⟨l,s,hl,h₁,h₂⟩ := h
  have h := grouped (s := s) (n := n) (m := m) (GaloisField 3 k) hl
    (by rw [hq]; exact hm) (by rw [hq]; exact h₁)
  rw [hq] at h
  have hc : (gamma n : ℝ) * (2^s * ((3:ℝ)^k)^l) ≤ 2^n := by exact_mod_cast h
  have hg : (0:ℝ) < gamma n := by exact_mod_cast gamma_pos n
  exact (mul_lt_mul_of_pos_left h₂ hg).trans_le
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc (by linarith))

end Cover

/-- Binary radius-one covering density tends to one, over all dimensions. -/
theorem covering_density :
    Tendsto (fun n : ℕ => (gamma n : ℝ) * ((n:ℝ)+1) / 2^n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    refine Eventually.of_forall fun n => ha.trans_le ?_
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast gamma_volume n
  · intro b hb
    obtain ⟨c,hc,hb'⟩ := exists_between hb
    have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (c/(b-c)))
    filter_upwards [Cover.eventual_bound hc,he,eventually_gt_atTop 0] with n hn ht hn₀
    have hpos : (0:ℝ) < n := by exact_mod_cast hn₀
    have hs : c * ((n:ℝ)+1) < b*n := by
      have : c < (n:ℝ) * (b-c) := (div_lt_iff₀ (sub_pos.mpr hb')).mp ht
      linarith
    rw [div_lt_iff₀ (by positivity)]
    apply (mul_lt_mul_right hpos).mp
    calc
      _ = (gamma n : ℝ) * n * ((n:ℝ)+1) := by ring
      _ < c * 2^n * ((n:ℝ)+1) := mul_lt_mul_of_pos_right hn (by positivity)
      _ = c * ((n:ℝ)+1) * 2^n := by ring
      _ < b * n * 2^n := mul_lt_mul_of_pos_right hs (by positivity)
      _ = _ := by ring

theorem loss_equivalent :
    (fun n : ℕ => 1 - loss n) ~[atTop] (fun n : ℕ => 1 / ((n:ℝ)+1)) := by
  apply isEquivalent_of_tendsto_one' (fun _ h => False.elim ((by positivity : (1:ℝ)/_ ≠ 0) h))
  apply covering_density.congr
  intro n
  simp only [Pi.div_apply,loss,sub_sub_cancel,div_div_eq_mul_div,div_one]
  ring

/-- Section 4.4 in the original path dimension. -/
theorem lambda_equivalent :
    (fun d : ℕ => 1 - Λ d) ~[atTop] (fun d : ℕ => 1 / (↑(d/2) + (1:ℝ))) :=
  loss_equivalent.comp_tendsto (Nat.tendsto_div_const_atTop (by decide : (2:ℕ) ≠ 0))

end FirstBatch.III
