import FirstBatch.III.Blocks
import FirstBatch.III.Cost

/-! # Potentials on the slices in (9)

Both directions of the comparison use the same layout. The sign of the perturbation
may be either positive or negative. -/

noncomputable section
open Finset
namespace FirstBatch.III.Layout

variable {d a n : ℕ} (L : Layout d a n) {h : Fin (n+1) → Fin (a+1)}

def onSlice (h : Fin (n+1) → Fin (a+1)) (s : Word a) (b : Bit) (t : Word n) :=
  L.grid (Translation.slice h) b (s,t)

private def paired (h : Fin (n+1) → Fin (a+1)) (i : Fin (n+1)) (y y' : Word d) :=
  L.U 1 y' = flip (L.U 1 y) (h i) ∧ L.V 1 y' = flip (L.V 1 y) i

private theorem paired_symm {i : Fin (n+1)} {y y' : Word d} (hp : L.paired h i y y') :
    L.paired h i y' y := by
  unfold paired
  rw [hp.1, hp.2, flip_self, flip_self]
  exact ⟨rfl,rfl⟩

private theorem paired_iff (h : Fin (n+1) → Fin (a+1)) (i : Fin (n+1))
    (s : Word a) (b : Bit) (t w : Word n) :
    L.paired h i (L.onSlice h s b t) (L.onSlice h s (b+1) w) ↔
    extend (1+b+1) w = flip (extend (1+b) t) i := by
  simp only [paired, onSlice, U_grid, V_grid, ← add_assoc]
  refine ⟨And.right, fun he => ⟨?_, he⟩⟩
  rw [he, Translation.slice_flip]
  exact (add_assoc _ _ _).symm

private theorem slice_step (h : Fin (n+1) → Fin (a+1)) (s : Word a) (b : Bit)
    {t w : Word n} (htw : Near t w) :
    ∃ i, L.paired h i (L.onSlice h s b t) (L.onSlice h s (b+1) w) := by
  obtain ⟨i,hi⟩ := (near_extend (1+b)).mp htw
  exact ⟨i, (L.paired_iff ..).mpr hi⟩

private theorem slice_neighbor (h : Fin (n+1) → Fin (a+1)) (i : Fin (n+1))
    (s : Word a) (b : Bit) (t : Word n) :
    ∃ w, Near t w ∧ L.paired h i (L.onSlice h s b t) (L.onSlice h s (b+1) w) := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨t, Near.refl _, (L.paired_iff ..).mpr ?_⟩
    rw [flip_extend_zero]
  | succ i =>
    refine ⟨flip t i, Or.inr ⟨i,rfl⟩, (L.paired_iff ..).mpr ?_⟩
    rw [flip_extend_succ]

private theorem paired_step {i : Fin (n+1)} {y y' : Word d} (hp : L.paired h i y y')
    (x : Word d) : r x y' ≤ r x y + 1 := by
  have h' := L.distance x y'
  rw [hp.1, hp.2] at h'
  have h₀ := L.distance x y
  have hu := dist_flip_le (L.U 0 x) (L.U 1 y) (h i)
  have hv := dist_flip_le (L.V 0 x) (L.V 1 y) i
  omega

private theorem paired_drop {i : Fin (n+1)} {y y' : Word d} (hp : L.paired h i y y')
    (x : Word d) (hxy : L.U 0 x (h i) ≠ L.U 1 y (h i) ∨ L.V 0 x i ≠ L.V 1 y i) :
    r x y' ≤ r x y := by
  have h' := L.distance x y'
  rw [hp.1, hp.2] at h'
  have h₀ := L.distance x y
  have hu := dist_flip_le (L.U 0 x) (L.U 1 y) (h i)
  have hv := dist_flip_le (L.V 0 x) (L.V 1 y) i
  rcases hxy with he | he <;> have := dist_flip_drop he <;> omega

private theorem mismatch (hs : Function.Surjective h) (x y : Word d) :
    ∃ i, L.U 0 x (h i) ≠ L.U 1 y (h i) ∨ L.V 0 x i ≠ L.V 1 y i := by
  by_contra! he
  have hu : L.U 0 x = L.U 1 y := by
    funext j
    obtain ⟨i, rfl⟩ := hs j
    exact (he i).1
  have hv : L.V 0 x = L.V 1 y := funext fun i => (he i).2
  have hh := L.distance x y
  rw [hu,hv,hammingDist_self,hammingDist_self] at hh
  omega

variable {c : Cost} {f g : Word d → ℝ}

private theorem potential_step (ht : Tight c.fare f g)
    {y y' : Word d} (hs : ∀ x, r x y' ≤ r x y + 1) : g y' ≤ g y + 1 := by
  obtain ⟨x,hx⟩ := ht.2 y
  have hh := ht.1 x y'
  change f x + g y' ≤ c (r x y') at hh
  change f x + g y = c (r x y) at hx
  linarith only [hx, hh, c.step_le (hs x)]

/-- Lemma 3, both local inequalities, for the actual minimizing transport potentials. -/
theorem slice_local (hs : Function.Surjective h) (ht : Tight c.fare f g)
    (s : Word a) (b : Bit) (t : Word n) :
    (∀ w, Near t w → |g (L.onSlice h s (b+1) w) - g (L.onSlice h s b t)| ≤ 1) ∧
    ∃ w, Near t w ∧ g (L.onSlice h s (b+1) w) ≤ g (L.onSlice h s b t) := by
  constructor
  · intro w hw
    obtain ⟨i,hi⟩ := L.slice_step h s b hw
    exact abs_sub_le_iff.mpr ⟨by linarith [potential_step ht (L.paired_step hi)],
      by linarith [potential_step ht (L.paired_step (L.paired_symm hi))]⟩
  · obtain ⟨x,hx⟩ := ht.2 (L.onSlice h s b t)
    obtain ⟨i,hi⟩ := L.mismatch hs x (L.onSlice h s b t)
    obtain ⟨w,hw,hp⟩ := L.slice_neighbor h i s b t
    refine ⟨w,hw,?_⟩
    have hc := c.mono (L.paired_drop hp x hi)
    have hf := ht.1 x (L.onSlice h s (b+1) w)
    simp only [Cost.fare] at hf hx
    linarith only [hc,hf,hx]

/-- Lemma 3 after passing from the local inequalities to a dominating set. -/
theorem slice_potential (hs : Function.Surjective h) (ht : Tight c.fare f g)
    (s : Word a) (b : Bit) :
    (∑ w, g (L.onSlice h s (b+1) w)) - (∑ t, g (L.onSlice h s b t)) ≤
      (2:ℝ)^n - gamma n := by
  apply slice_bound (fun t => g (L.onSlice h s (b+1) t)) (fun t => g (L.onSlice h s b t))
  · intro t w htw
    have hu := (abs_sub_le_iff.mp ((L.slice_local hs ht s b t).1 w htw)).1
    linarith
  exact fun t => (L.slice_local hs ht s b t).2

theorem mean_side (ht : Tight c.fare f g) (b : Bit) :
    (L.side (b+1)).mean g - (L.side b).mean g ≤ loss n := by
  obtain ⟨h, hs⟩ := L.has_surjection
  have hh := sum_le_sum (s := univ) fun s _ => L.slice_potential hs ht s b
  rw [← L.map_grid (Translation.slice h), ← L.map_grid (Translation.slice h) b,
    Law.mean_map, Law.mean_map, Law.mean_uniform, Law.mean_uniform, ← sub_div]
  simp only [sum_sub_distrib, sum_const, card_univ, card_word, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, onSlice] at hh
  rw [div_le_iff₀ (by positivity : 0 < (Fintype.card (Seed a n) : ℝ))]
  simp only [Fintype.sum_prod_type, Fintype.card_prod, card_word, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, loss]
  refine hh.trans_eq ?_
  field_simp
  ring

theorem mean_side_abs (ht : Tight c.fare f g) :
    |(L.side 1).mean g - (L.side 0).mean g| ≤ loss n := by
  rw [abs_sub_le_iff]
  exact ⟨by simpa using L.mean_side ht 0, by simpa using L.mean_side ht 1⟩

private theorem upper_directed (c : Cost) (p q q' : Law (Word d)) {s : ℝ}
    (he : Shift q q' (L.side 0) (L.side 1) s) :
    F c p q' - F c p q ≤ tv q q' * loss n := by
  obtain ⟨f, g, ht, hupper⟩ := F_sensitivity c p q q'
  rw [he.mean] at hupper
  rw [he.tv_eq L.side_disjoint]
  exact hupper.trans ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (L.mean_side_abs ht) (abs_nonneg _)))

theorem upper (c : Cost) (p q q' : Law (Word d)) {s : ℝ}
    (he : Shift q q' (L.side 0) (L.side 1) s) :
    |F c p q' - F c p q| ≤ tv q q' * loss n := by
  rw [abs_sub_le_iff]
  refine ⟨L.upper_directed c p q q' he, ?_⟩
  rw [tv_comm]
  apply L.upper_directed c p q' q (s := -s)
  intro y
  rw [neg_mul, ← he y, neg_sub]

end FirstBatch.III.Layout
