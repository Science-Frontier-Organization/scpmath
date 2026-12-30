import FirstBatch.IV.Relabel
import FirstBatch.IV.Intervals
import FirstBatch.IV.BoxLaw
import Mathlib.Order.Interval.Finset.Nat

/-! # An occupied-cell approximation to the interval model

A point in an off-diagonal box is coded by its ordered pair of endpoint
cells. Its interval includes both endpoint cells. Thus packs on this grid
remain packs under arbitrary changes of the endpoints inside their cells.
For equally spaced cells the finite law is exactly stationary.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

abbrev Edge := ℕ × ℕ
abbrev Config := Finset Edge

def window (l r : ℕ) : Config :=
  (Ico l r ×ˢ Ico l r).filter fun e => e.1 < e.2

def bridge (l u r : ℕ) : Config := Ico l u ×ˢ Ico u r

def arc (e : Edge) : Arc ℕ :=
  ⟨2*e.1, 2*max e.1 e.2 + 1, by omega⟩

def Z (S : Config) : ℝ := countPacks (sep arc) S
def F (S : Config) := logPacks (sep arc) S
def G (S : Config) : ℝ := 1 / Z S

variable {l u r a b : ℕ} {S : Config} {e : Edge}

@[simp] lemma mem_window : e ∈ window l r ↔ l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < r := by
  simp only [window,mem_filter,mem_product,mem_Ico]
  omega

@[simp] lemma mem_bridge : e ∈ bridge l u r ↔
    l ≤ e.1 ∧ e.1 < u ∧ u ≤ e.2 ∧ e.2 < r := by
  simp [bridge,and_assoc]

lemma window_mono (hl : l ≤ a) (hr : b ≤ r) : window a b ⊆ window l r := by
  intro i hi
  simp only [mem_window] at *
  omega

lemma bridge_subset (l u r : ℕ) : bridge l u r ⊆ window l r := by
  intro i hi
  rw [mem_bridge] at hi
  rw [mem_window]
  omega

lemma window_disjoint (hu : u ≤ a) : Disjoint (window l u) (window a r) := by
  rw [disjoint_left]
  intro i hi hi'
  simp only [mem_window] at *
  omega

lemma window_empty (h : r ≤ l + 1) : window l r = ∅ := by
  ext i
  simp
  omega

lemma window_card_le (l r : ℕ) : (window l r).card ≤ (r-l)^2 := by
  unfold window
  refine (card_filter_le _ _).trans ?_
  rw [card_product,Nat.card_Ico,sq]

lemma left_eq (hs : S ⊆ window l r) (u : ℕ) :
    leftOf arc S (2*u) = S ∩ window l u := by
  ext i
  simp only [leftOf,arc,mem_filter,mem_inter,mem_window]
  refine and_congr_right fun hi => ?_
  have hi' := mem_window.mp (hs hi)
  omega

lemma right_eq (hs : S ⊆ window l r) (u : ℕ) :
    rightOf arc S (2*u) = S ∩ window u r := by
  ext i
  simp only [rightOf,arc,mem_filter,mem_inter,mem_window]
  refine and_congr_right fun hi => ?_
  have hi' := mem_window.mp (hs hi)
  omega

lemma crosses_eq (hs : S ⊆ window l r) (u : ℕ) :
    crosses arc S (2*u) = S ∩ bridge l u r := by
  ext i
  simp only [crosses,arc,mem_filter,mem_inter,mem_bridge]
  refine and_congr_right fun hi => ?_
  have hi' := mem_window.mp (hs hi)
  omega

lemma inside_left (hs : S ⊆ window l r) (u i : ℕ) :
    within arc S (2*i) (2*u) = S ∩ window i u := by
  ext x
  simp only [within,arc,mem_filter,mem_inter,mem_window]
  refine and_congr_right fun hx => ?_
  have hx' := mem_window.mp (hs hx)
  omega

lemma inside_right (hs : S ⊆ window l r) (u j : ℕ) :
    within arc S (2*u) (2*j+1) = S ∩ window u (j+1) := by
  ext x
  simp only [within,arc,mem_filter,mem_inter,mem_window]
  refine and_congr_right fun hx => ?_
  have hx' := mem_window.mp (hs hx)
  omega

lemma one_le_Z (S : Config) : 1 ≤ Z S := by
  unfold Z
  exact_mod_cast countPacks_pos (sep arc) S

lemma Z_pos (S : Config) : 0 < Z S := zero_lt_one.trans_le (one_le_Z S)
lemma F_nonneg (S : Config) : 0 ≤ F S := logPacks_nonneg _ _
lemma G_pos (S : Config) : 0 < G S := one_div_pos.mpr (Z_pos S)
lemma G_le_one (S : Config) : G S ≤ 1 := (div_le_iff₀ (Z_pos S)).mpr (by simpa using one_le_Z S)

lemma G_eq (S : Config) : G S = Real.exp (-F S) := by
  rw [Real.exp_neg,show F S = Real.log (Z S) from rfl,Real.exp_log (Z_pos S)]
  exact one_div _

lemma defect_eq (hs : S ⊆ window l r) (u : ℕ) :
    cutDefect arc S (2*u) = F S - F (S ∩ window l u) - F (S ∩ window u r) := by
  rw [cutDefect,left_eq hs u,right_eq hs u]
  rfl

lemma G_submul (hs : S ⊆ window l r) (u : ℕ) :
    G S ≤ G (S ∩ window l u) * G (S ∩ window u r) := by
  rw [G_eq,G_eq,G_eq,← Real.exp_add,Real.exp_le_exp]
  linarith [cutDefect_nonneg arc S (2*u),defect_eq hs u]

lemma weight_le (hs : S ⊆ window l r) (h : e ∈ crosses arc S (2*u)) :
    cutWeight arc S (2*u) e ≤ G (S ∩ window e.1 u) * G (S ∩ window u (e.2+1)) := by
  have he := mem_window.mp (hs (mem_filter.mp h).1)
  refine (cutWeight_le arc S (2*u) h).trans ?_
  rw [show (arc e).lo = 2*e.1 from rfl,
    show (arc e).hi = 2*e.2 + 1 by simp [arc,max_eq_right he.2.1.le],
    inside_left hs,inside_right hs]
  simp [G,Z,mul_comm]

/-- Translating the lattice does not change pack counts. -/
def shift (a : ℕ) (e : Edge) : Edge := (a+e.1,a+e.2)

lemma shift_injective (a : ℕ) : Function.Injective (shift a) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [shift] using h

lemma sep_shift (i j : Edge) : sep arc (shift a i) (shift a j) ↔ sep arc i j := by
  unfold sep arc shift
  dsimp
  omega

lemma window_shift (a n : ℕ) : (window 0 n).image (shift a) = window a (a+n) := by
  ext i
  rw [mem_image,mem_window]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [mem_window] at hj
    dsimp [shift]
    omega
  · intro hi
    refine ⟨(i.1-a,i.2-a),mem_window.mpr ?_,Prod.ext ?_ ?_⟩ <;> dsimp [shift] <;> omega

lemma count_shift (a : ℕ) (S : Config) :
    countPacks (sep arc) (S.image (shift a)) = countPacks (sep arc) S :=
  (countPacks_image (shift_injective a).injOn (fun _ _ _ _ _ => (sep_shift _ _).symm)).symm

lemma F_shift (a : ℕ) (S : Config) : F (S.image (shift a)) = F S := by
  simp [F,logPacks,count_shift]

lemma avg_shift (c : Set.Icc (0:ℝ) 1) (a n : ℕ) (f : Config → ℝ) :
    (bits (fun _ => c) (window a (a+n))).avg f =
    (bits (fun _ => c) (window 0 n)).avg (fun S => f (S.image (shift a))) := by
  rw [← window_shift]
  exact (avg_bits_image (shift_injective a).injOn (fun _ _ => rfl) f).symm

end
end FirstBatch.IV.Grid
