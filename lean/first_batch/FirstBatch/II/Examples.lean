import FirstBatch.II.Asymptotic
import FirstBatch.II.Partitions
import FirstBatch.II.Exact
import Mathlib.Data.Finite.Sum

/-! # The examples in §1.1 and at the end of §4. -/

namespace FirstBatch.II

def square : Pattern := Pattern.basePattern.L
def twoThirds : Pattern := square.R

theorem square_pair : Pair square 1 2 := (Pair.base (by decide : 0 < 1)).left
theorem twoThirds_pair : Pair twoThirds 2 3 := square_pair.right

theorem square_cost {n : ℕ} (hn : 0 < n) :
    D (square.task n) = ⌊Real.sqrt n⌋₊ := by
  rw [square.deterministic hn,Real.sqrt_eq_rpow]
  have h := square_pair.floor_bounds hn
  simp only [pow_one,Nat.cast_one,Nat.cast_ofNat] at h
  exact le_antisymm h.2 h.1

/-- The empty padding in a single fixed shape needs no information. -/
theorem fixed_shape {X Y : Type} (C : Chart X Y) :
    D (wordTask (fun _ : Unit => C) C.len) = C.net.cap := by
  have hs : Separated (fun _ : Unit => C) :=
    ⟨fun i j _ _ _ => Subsingleton.elim i j,fun i j _ _ _ => Subsingleton.elim i j⟩
  have hm : Maximum (fun _ : Unit => C) C.len C.net.cap :=
    ⟨fun _ _ => le_rfl,(),rfl,rfl⟩
  exact (hs.local hm).D_eq.trans (index_D _)

theorem square_fixed (t : Blocks ℕ) :
    D (wordTask (fun _ : Unit => square.F t) (square.width t)) =
      min (t.sum (fun _ => 1)) (t.least (fun i => i+1)) :=
  (fixed_shape (square.F t)).trans (Pattern.basePattern.L_value t)

def grid (r m : ℕ) :=
  Blocks.build (fun i => (seeds i).blockL) (Blocks.many r m)

theorem grid_par (r m : ℕ) :
    Finite (grid r m).P.Path ∧ Nat.card (grid r m).P.Path = m+1 := by
  induction m with
  | zero =>
    change Finite (Fin 1) ∧ Nat.card (Fin 1) = 1
    exact ⟨inferInstance,by simp [Nat.card_eq_fintype_card]⟩
  | succ m ih =>
    obtain ⟨h,g⟩ := ih
    change Finite (Fin 1 ⊕ (grid r m).P.Path) ∧ Nat.card (Fin 1 ⊕ (grid r m).P.Path) = m+1+1
    refine ⟨inferInstance,?_⟩
    rw [Nat.card_sum,g]
    simp [Nat.card_eq_fintype_card,add_comm]

theorem grid_ser (r m : ℕ) : Nat.card (grid r m).S.Path = (r+1)^(m+1) := by
  induction m with
  | zero =>
    change Nat.card (Fin (r+1)) = _
    simp [Nat.card_eq_fintype_card]
  | succ m ih =>
    change Nat.card (Fin (r+1) × (grid r m).S.Path) = _
    rw [Nat.card_prod,ih,pow_succ _ (m+1)]
    simp [Nat.card_eq_fintype_card,mul_comm]

/-- All paths are legal for zero coloring. A square grid of side r has
r^(r+1) different choices of paths. -/
theorem square_queries {r : ℕ} (hr : 0 < r) :
    let C := (grid (r-1) (r-1)).chart
    (∀ p, C.net.Mono (fun _ => false) p false) ∧ Nat.card C.net.Path = r^(r+1) := by
  refine ⟨fun _ => Net.mono_const _ _ _,?_⟩
  change Nat.card ((grid (r-1) (r-1)).P.Path × (grid (r-1) (r-1)).S.Path) = _
  rw [Nat.card_prod,(grid_par _ _).2,grid_ser,Nat.sub_add_cancel hr,pow_succ]
  exact mul_comm _ _

private theorem square_small (m : ℕ) (h : 0 < m) (c : ℕ) (e : m < (c+1)^2) :
    square.k m ≤ c := by
  have a := square_pair.k_upper h
  rw [pow_one] at a
  by_contra g
  have b := Nat.pow_le_pow_left (show c+1 ≤ square.k m by omega) 2
  omega

private theorem six_bound (w : Ordered) (h : w ∈ partitions 6) : square.scoreR w ≤ 2 := by
  change w.sum Subtype.val = 6 at h
  by_contra g
  have hh : 3 ≤ square.scoreR w := by omega
  obtain ⟨s,l⟩ := Nat.le_min.mp hh
  cases w with
  | last i =>
    change i.val = 6 at h
    change 3 ≤ square.k i.val at s
    rw [h] at s
    have := square_small 6 (by decide) 2 (by decide)
    omega
  | cons i w =>
    change i.val + w.sum Subtype.val = 6 at h
    obtain ⟨a,d⟩ := Nat.le_min.mp l
    have hi : 3 ≤ i.val := a
    have hw : 3 ≤ w.sum Subtype.val := d.trans (w.least_le_sum _)
    have h3 : i.val = 3 := by omega
    have h4 : w.sum Subtype.val = 3 := by omega
    cases w with
    | last j =>
      change j.val = 3 at h4
      change 3 ≤ square.k i.val + square.k j.val at s
      rw [h3,h4] at s
      have := square_small 3 (by decide) 1 (by decide)
      omega
    | cons j t =>
      obtain ⟨a',d'⟩ := Nat.le_min.mp d
      have hj : 3 ≤ j.val := a'
      have ht : 3 ≤ t.sum Subtype.val := d'.trans (t.least_le_sum _)
      change j.val + t.sum Subtype.val = 3 at h4
      omega

theorem twoThirds_six : twoThirds.k 6 = 2 := by
  obtain ⟨w,hw,e⟩ := (square.ordered_R (by decide : 0 < 6)).1
  apply le_antisymm
  · exact e ▸ six_bound w hw
  · let u : Ordered := .last ⟨6,by decide⟩
    have a : 2 ≤ square.k 6 := by
      have g := square_pair.at_power (by decide : 0 < 2)
      exact (show 2 = square.k (2^2) by simpa using g.symm).trans_le
        (square.k_mono (by decide))
    have g := square.scoreR_le (n := 6) (w := u) rfl
    exact le_trans (show 2 ≤ min (square.k 6) 6 from le_min a (by decide)) g

theorem twoThirds_seven : twoThirds.k 7 = 3 := by
  apply le_antisymm
  · have h := twoThirds_pair.k_upper (by decide : 0 < 7)
    by_contra g
    have b := pow_le_pow_left₀ (by decide : (0:ℕ) ≤ 4) (show 4 ≤ twoThirds.k 7 by omega) 3
    exact (by decide : ¬ (4:ℕ)^3 ≤ (7:ℕ)^2) (b.trans h)
  · let w : Ordered := .cons ⟨3,by decide⟩ (.last ⟨4,by decide⟩)
    have g := square.scoreR_le (n := 7) (w := w) rfl
    have a : 1 ≤ square.k 3 := square.k_pos (by decide)
    have b : square.k 4 = 2 := square_pair.at_power (by decide : 0 < 2)
    exact le_trans (show 3 ≤ min (square.k 3 + square.k 4) (min 3 4) by omega) g

theorem six_floor : ⌊(6:ℝ)^((2:ℝ)/3)⌋₊ = 3 := by
  have e := pow_le_rpow_iff (m := 3) (p := 2) (n := 6) (by decide : 0 < 3)
  have f := pow_le_rpow_iff (m := 4) (p := 2) (n := 6) (by decide : 0 < 3)
  norm_num at e f
  apply le_antisymm
  · have g : ⌊(6:ℝ)^((2:ℝ)/3)⌋₊ < 4 := by
      rw [Nat.floor_lt (by positivity)]
      norm_num
      exact f
    omega
  · exact Nat.le_floor (by norm_num; exact e)

end FirstBatch.II
