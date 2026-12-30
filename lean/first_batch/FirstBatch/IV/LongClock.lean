import FirstBatch.IV.ClockGrid
import Mathlib.Algebra.BigOperators.Intervals

/-! # Uniform occupied-window geometry on the square-root clock -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section

variable {b n a u r p i j : ℕ} {R : ℝ}

def stepSize (b : ℕ) := 3 * width b 0
def cutoff (b p : ℕ) := ((p:ℝ)+1) * stepSize b
def Long (b : ℕ) (R : ℝ) (i j : ℕ) := i < j ∧ R < clock b j - clock b i

structure Block (b a u : ℕ) : Prop where
  order : a < u
  lower : 2 * width b 0 ≤ clock b u - clock b a
  upper : clock b u - clock b a ≤ stepSize b

lemma stepSize_nonneg (b : ℕ) : 0 ≤ stepSize b :=
  mul_nonneg (by norm_num) (width_nonneg b 0)

lemma cutoff_ge (b p : ℕ) : stepSize b ≤ cutoff b p := by
  unfold cutoff
  exact le_mul_of_one_le_left (stepSize_nonneg b) (by simp)

lemma cutoff_nonneg (b p : ℕ) : 0 ≤ cutoff b p :=
  (stepSize_nonneg b).trans (cutoff_ge b p)

lemma initial_width (b : ℕ) : width b 0 = 2*Real.sqrt b := by
  simp [width,clock]

lemma width_two (hb : 0 < b) : 2 ≤ width b 0 := by
  have h : 1 ≤ Real.sqrt b := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast hb
  rw [initial_width]
  linarith

lemma block_exists (hb : 0 < b) (h : stepSize b ≤ clock b r - clock b a) :
    ∃ u ≤ r, Block b a u := by
  have h₁ : ∃ j, 2 * width b 0 ≤ clock b j - clock b a :=
    ⟨r,by unfold stepSize at h; linarith [width_two hb]⟩
  let j := Nat.find h₁
  have hj : 2 * width b 0 ≤ clock b j - clock b a := Nat.find_spec h₁
  have hj' : a < j := by
    by_contra! h'
    linarith [clock_mono b h',width_two hb]
  have h₂ : j ≤ r := Nat.find_min' h₁ (by unfold stepSize at h; linarith [width_two hb])
  have h₃ : ¬2 * width b 0 ≤ clock b (j-1) - clock b a :=
    Nat.find_min h₁ (show j-1 < j by omega)
  have h₄ := width_antitone hb (Nat.zero_le (j-1))
  rw [width,show j-1+1 = j by omega] at h₄
  refine ⟨j,h₂,hj',hj,?_⟩
  unfold stepSize
  linarith

lemma Block.large (h : Block b a u) (hb : 0 < b) :
    4*u ≤ (u-a)^2 := by
  have hl := h.lower
  rw [initial_width,clock,clock] at hl
  have hs : 2 ≤ Real.sqrt u - Real.sqrt a := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*Real.sqrt b by positivity)
    linarith
  have hm := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ Real.sqrt u + Real.sqrt a by positivity)
  have hd : 2 * Real.sqrt u ≤ (u:ℝ) - a := by
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ u),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ a),Real.sqrt_nonneg (a:ℝ)]
  have he := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← Nat.cast_sub h.order.le] at he
  norm_num at he
  exact_mod_cast he

lemma Block.fine (h : Block b a u) (hb : 0 < b) (hu : u ≤ n+1) :
    mark b (mesh b n) a + 2 * mesh b n ≤ mark b (mesh b n) u := by
  let M := mesh b n
  have hm : 0 < M := mesh_pos b n
  have hd : (a:ℝ)/M ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (h.order.le.trans hu).trans (mesh_length b n)
  have hs : (mark b M a:ℝ)/M + 2 ≤ (mark b M u:ℝ)/M := by
    linarith [mark_upper b hm a,mark_lower b hm u,h.lower,width_two hb]
  field_simp at hs
  rw [div_le_div_iff_of_pos_right (by positivity)] at hs
  exact_mod_cast hs

lemma Long.gap (hb : 0 < b) (h : Long b (cutoff b p) i j) :
    (p:ℝ)*stepSize b ≤ clock b j - clock b (i+1) := by
  have hl := h.2
  rw [cutoff,add_mul,one_mul] at hl
  have hw := width_antitone hb (Nat.zero_le i)
  rw [width] at hw
  unfold stepSize at *
  linarith [width_two hb]

/-- Abstract iteration of one-block contraction. -/
lemma iterate_blocks (hb : 0 < b) {G : ℕ → ℕ → ℝ}
    (h₀ : ∀ a r, G a r ≤ 1)
    (h₁ : ∀ a u r, 0 < a → u ≤ r → r ≤ n → Block b a u →
      G a r ≤ (3/4)*G u r)
    (ha : 0 < a) (hr : r ≤ n)
    (h : (p:ℝ)*stepSize b ≤ clock b r - clock b a) : G a r ≤ (3/4)^p := by
  induction p generalizing a with
  | zero => simpa using h₀ a r
  | succ p ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h
    have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (stepSize_nonneg b)
    obtain ⟨u,hu,hb'⟩ := block_exists hb (show stepSize b ≤ clock b r - clock b a by linarith)
    rw [pow_succ']
    refine (h₁ _ _ _ ha hu hr hb').trans ?_
    exact mul_le_mul_of_nonneg_left
      (ih (ha.trans hb'.order) (by linarith [hb'.upper])) (by norm_num)

end
end FirstBatch.IV.ClockGrid
