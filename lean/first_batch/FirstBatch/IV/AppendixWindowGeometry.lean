import FirstBatch.IV.Clock

/-! # Appendix C.1. The exact half-open index sets at an arbitrary window height -/

namespace FirstBatch.IV.Windows.Halves
open Finset
noncomputable section

def scale (b : ℕ) (h : ℝ) := h^2/(4*b)
def zone (a u v : ℝ) : Finset ℕ := Ico ⌈u^2*a⌉₊ ⌈v^2*a⌉₊
def left (a r : ℝ) := zone a r (r+1/2)
def right (a r : ℝ) := zone a (r+1/2) (r+1)

variable {b i j : ℕ} {a r h u v : ℝ}

lemma scale_large (hb : 0 < b) (hh : 4*Real.sqrt b ≤ h) : 4 ≤ scale b h := by
  rw [scale,le_div_iff₀ (by positivity)]
  have hl := pow_le_pow_left₀ (show 0 ≤ 4 * Real.sqrt b by positivity) hh 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg b)] at hl
  linarith

lemma above (hb : 0 < b) (hh : 0 ≤ h) (hu : 0 ≤ u) (i : ℕ) :
    u*h ≤ clock b i ↔ u^2 * scale b h ≤ i := by
  rw [← sq_le_sq₀ (mul_nonneg hu hh) (clock_nonneg _ _),clock_sq,mul_pow,scale,
    ← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (i:ℝ)]

lemma zone_mem :
    i ∈ zone a u v ↔ u^2*a ≤ i ∧ (i:ℝ) < v^2*a := by
  rw [zone,mem_Ico,Nat.ceil_le,Nat.lt_ceil]

theorem equationC1 (hb : 0 < b) (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ℕ) :
    (u*h ≤ clock b i ∧ clock b i < v*h) ↔
      u^2 * scale b h ≤ i ∧ (i:ℝ) < v^2 * scale b h := by
  rw [above hb hh hu,← not_le,above hb hh hv,not_le]

theorem zone_card (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : u ≤ v) :
    |((zone a u v).card:ℝ) - (v^2-u^2)*a| ≤ 1 := by
  have ht := Nat.ceil_mono (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hv 2) ha)
  rw [zone,Nat.card_Ico,Nat.cast_sub ht,abs_le]
  have h₁ := Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg u) ha)
  have h₂ := Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg v) ha)
  constructor <;> linarith [Nat.le_ceil (u^2*a),Nat.le_ceil (v^2*a)]

theorem equationC2 (ha : 0 ≤ a) (hr : 0 ≤ r) :
    |((zone a r (r+1)).card:ℝ) - (2*r+1)*a| ≤ 1 := by
  rw [← show (r+1)^2-r^2 = 2*r+1 by ring]
  exact zone_card ha hr (by linarith)

theorem half_sizes (ha : 4 ≤ a) (hr : 0 ≤ r) :
    r*a ≤ (left a r).card ∧ r*a ≤ (right a r).card := by
  have hp : 0 ≤ a := by linarith
  have h₁ := (abs_le.mp (zone_card hp hr (show r ≤ r+1/2 by linarith))).1
  have h₂ := (abs_le.mp (zone_card hp (show 0 ≤ r+1/2 by linarith)
    (show r+1/2 ≤ r+1 by linarith))).1
  unfold left right
  constructor <;> linarith

lemma before (hj : j ∈ left a r) (hi : i ∈ right a r) : j < i :=
  Nat.cast_lt.mp ((zone_mem.mp hj).2.trans_le (zone_mem.mp hi).1)

lemma right_pos (ha : 0 < a) (hr : 0 ≤ r) (hi : i ∈ right a r) : 0 < i := by
  have h := (zone_mem.mp hi).1
  have : 0 < r+1/2 := by linarith
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h)

lemma right_top (ha : 0 ≤ a) (hr : 1 ≤ r) (hi : i ∈ right a r) :
    (i:ℝ) ≤ 4*r^2*a := by
  have he : (r+1)^2 ≤ 4*r^2 := by nlinarith
  exact (zone_mem.mp hi).2.le.trans (mul_le_mul_of_nonneg_right he ha)

theorem equationC3 (ha : 4 ≤ a) (hr : 1 ≤ r) (hi : i ∈ right a r) :
    1/(4*r) ≤ ((left a r).card:ℝ) / i := by
  have hi' := right_pos (by linarith : 0 < a) (by linarith) hi
  have hr' : 0 < r := by linarith
  have h := (half_sizes ha hr'.le).1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [right_top (by linarith : 0 ≤ a) hr hi,
    mul_le_mul_of_nonneg_right h (show 0 ≤ 4*r by positivity)]

end
end FirstBatch.IV.Windows.Halves
