import FirstBatch.IV.PPPCutRatio

/-! # Equation (3.9). Unit windows adjacent to a cut -/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory Finset Real AddOne
open scoped Classical
noncomputable section

def tile (a : ℝ) : Set Plane := {z | a ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < a+1}
def left (u : ℝ) (k : ℕ) := u - ((k:ℝ)+1)
def right (u : ℝ) (k : ℕ) := u + k

def flag (n : ℕ) : ℕ := if n = 0 then 0 else 1
def active (C : Cloud) (a : ℝ) := flag (countIn (tile a) C)
def AL (u : ℝ) (C : Cloud) (i : ℕ) := ∑ k ∈ range i, active C (left u k)
def AR (u : ℝ) (C : Cloud) (j : ℕ) := ∑ k ∈ range j, active C (right u k)
def Aij (u : ℝ) (C : Cloud) (i j : ℕ) := AL u C i + AR u C j

variable {s u t a b : ℝ} {C : Cloud} {z : Plane}

lemma number_mono (hs : s ≤ a) (ht : b ≤ t) (C : Cloud) :
    number a b C ≤ number s t C := by
  apply countPacks_mono
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h₁,hs.trans h₂,h₃,h₄.trans ht⟩

lemma tile_count (a : ℝ) (C : Cloud) : 2 ^ active C a ≤ number a (a+1) C := by
  unfold active flag
  split_ifs with h
  · rw [pow_zero]
    exact number_pos ..
  · obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp hp
    have hp' : p ∈ windowPoints a (a+1) C := mem_filter.mpr ⟨h₁,h₂,h₃,h₄.le⟩
    have e : countPacks pairwiseFit {p} = 2 := by
      rw [countPacks_pairwise (by simp)]
      simp
    rw [pow_one,←e]
    exact countPacks_mono pairwiseFit (singleton_subset_iff.mpr hp')

lemma left_count (u : ℝ) (C : Cloud) (i : ℕ) :
    2 ^ AL u C i ≤ number (u-i) u C := by
  induction i with
  | zero => simpa [AL] using (show 1 ≤ number u u C from number_pos ..)
  | succ i ih =>
    have e : left u i + 1 = u-i := by unfold left; ring
    have h := tile_count (left u i) C
    rw [e] at h
    rw [AL,sum_range_succ,pow_add,mul_comm,Nat.cast_succ]
    exact (Nat.mul_le_mul h ih).trans (supermul
      (by unfold left; linarith : left u i ≤ u-i) (by simp) C)

lemma right_count (u : ℝ) (C : Cloud) (j : ℕ) :
    2 ^ AR u C j ≤ number u (u+j) C := by
  induction j with
  | zero => simpa [AR] using (show 1 ≤ number u u C from number_pos ..)
  | succ j ih =>
    rw [AR,sum_range_succ,pow_add,Nat.cast_succ,←add_assoc]
    exact (Nat.mul_le_mul ih (tile_count (right u j) C)).trans
      (supermul (by simp : u ≤ u+j) (by unfold right; linarith) C)

theorem eq39 (hz : z ∈ crossing s u t) (C : Cloud) :
    2 ^ AL u C ⌊u-z.1⌋₊ ≤ number z.1 u C ∧
    2 ^ AR u C ⌊z.2-u⌋₊ ≤ number u z.2 C := by
  constructor
  · refine (left_count u C _).trans (number_mono ?_ le_rfl C)
    linarith [Nat.floor_le (sub_nonneg.mpr hz.2.1.le)]
  · refine (right_count u C _).trans (number_mono le_rfl ?_ C)
    linarith [Nat.floor_le (sub_nonneg.mpr hz.2.2.1.le)]

def discount (n : ℕ) := (1/2:ℝ)^n

lemma discount_pos (n : ℕ) : 0 < discount n := by unfold discount; positivity
lemma discount_rpow (n : ℕ) : discount n = (2:ℝ)^(-(n:ℝ)) := by
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,discount,div_pow,one_pow,one_div]

lemma ratio_discount (hz : z ∈ crossing s u t) (C : Cloud) :
    ratio s u t C z ≤ discount (Aij u C ⌊u-z.1⌋₊ ⌊z.2-u⌋₊) := by
  obtain ⟨hl,hr⟩ := eq39 hz C
  apply (eq38 hz C).trans
  rw [discount,div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [Aij,pow_add]
  exact_mod_cast Nat.mul_le_mul hl hr

end
end FirstBatch.IV.Poisson.Cut
