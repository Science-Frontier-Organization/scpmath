import FirstBatch.IV.WindowEvent

/-! # Lemma 5.2 with any sufficiently large real window height

One lattice-aligned window of height H = 4√b fits in each window of
height h ≥ 2H. The selected indices are strictly increasing, so every
finite simultaneous omission bound carries over to these tests.
-/

namespace FirstBatch.IV.Windows.Wide
open MeasureTheory Finset ClockGrid
open scoped Classical
noncomputable section

variable {b i j r : ℕ} {h R : ℝ}

def sub (b : ℕ) (h : ℝ) (r : ℕ) := ⌈r*h/height b⌉₊
def first (b : ℕ) (h : ℝ) (i : ℕ) := ⌈clock b (i+1)/h⌉₊+1
def k (h R : ℝ) := ⌊R/(8*h)⌋₊
def block (b : ℕ) (h R : ℝ) (i : ℕ) := Ico (first b h i) (first b h i + 4*k h R)

lemma pos (hb : 0 < b) (hh : 2*height b ≤ h) : 0 < h := by linarith [height_pos hb]

lemma sub_left (hb : 0 < b) (h : ℝ) (r : ℕ) :
    r*h ≤ wall b (sub b h r) := by
  rw [wall,clock_edge,mul_comm (height b)]
  exact (div_le_iff₀ (height_pos hb)).mp (Nat.le_ceil _)

lemma sub_right (hb : 0 < b) (hh : 2*height b ≤ h) (r : ℕ) :
    wall b (sub b h r + 1) < (r+1:ℝ)*h := by
  have hp := pos hb hh
  have ht := height_pos hb
  have hg : ((sub b h r:ℝ)-1)*height b < r*h := by
    rw [← lt_div_iff₀ ht]
    linarith [show (sub b h r:ℝ) < r*h/height b+1 from Nat.ceil_lt_add_one (by positivity)]
  rw [wall,clock_edge,Nat.cast_succ]
  linarith

lemma sub_inj (hb : 0 < b) (hh : 2*height b ≤ h) : Function.Injective (sub b h) := by
  apply StrictMono.injective
  refine strictMono_nat_of_lt_succ fun r => ?_
  have he := sub_left hb h (r+1)
  rw [Nat.cast_succ] at he
  exact lt_of_not_ge fun hc => not_le.mpr ((sub_right hb hh r).trans_le he)
    ((wall_mono b) (hc.trans (Nat.le_succ _)))

lemma active (hr : r ∈ block b h R i) : 0 < r :=
  (Nat.succ_pos _).trans_le (mem_Ico.mp hr).1

lemma sub_pos (hb : 0 < b) (hh : 2*height b ≤ h) (hr : 0 < r) : 0 < sub b h r :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (Nat.cast_pos.mpr hr) (pos hb hh)) (height_pos hb))

lemma lower (hh : 0 < h) (hr : r ∈ block b h R i) :
    clock b (i+1) < r*h := by
  rw [← div_lt_iff₀ hh]
  exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (mem_Ico.mp hr).1)

lemma upper (hb : 0 < b) (hh : 2*height b ≤ h) (hR : 16*h ≤ R)
    (hl : Long b R i j) (hr : r ∈ block b h R i) :
    (r+1:ℝ)*h < clock b j := by
  have hp := pos hb hh
  have ht : 0 ≤ R := by linarith
  have hk : (k h R:ℝ)*(8*h) ≤ R := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hf : ((first b h i:ℝ)-2)*h < clock b (i+1) := by
    rw [← lt_div_iff₀ hp,first,Nat.cast_succ]
    linarith [Nat.ceil_lt_add_one (div_nonneg (clock_nonneg b (i+1)) hp.le)]
  have ht' := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (show r+1 ≤ first b h i+4*k h R from (mem_Ico.mp hr).2)) hp.le
  rw [Nat.cast_add (first b h i),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ] at ht'
  have hw := width_antitone hb (Nat.zero_le i)
  rw [width] at hw
  linarith [hl.2,show height b = 2 * width b 0 from rfl]

lemma count (b : ℕ) (h R : ℝ) (i : ℕ) : (block b h R i).card = 4*k h R := by
  rw [block,Nat.card_Ico,Nat.add_sub_cancel_left]

lemma k_ge (hp : 0 < h) (hR : 16*h ≤ R) : R/(16*h) ≤ k h R := by
  have h₁ := Nat.lt_floor_add_one (R/(8*h))
  rw [div_lt_iff₀ (by positivity)] at h₁
  rw [div_le_iff₀ (by positivity),k]
  linarith

lemma decay (hp : 0 < h) (hR : 16*h ≤ R) :
    (1/4:ℝ)^k h R ≤ Real.exp (-(R/(32*h))) := by
  have e : (1/4:ℝ) ≤ Real.exp (-(1/2)) := by linarith [Real.add_one_le_exp (-(1/2))]
  refine (pow_le_pow_left₀ (by norm_num) e (k h R)).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,
    show R/(32*h)=(R/(16*h))/2 by rw [div_div]; ring_nf]
  linarith [k_ge hp hR]

end
end FirstBatch.IV.Windows.Wide
