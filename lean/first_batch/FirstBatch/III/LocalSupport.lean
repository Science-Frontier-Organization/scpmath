import FirstBatch.III.Bits
import FirstBatch.III.Finite

/-! # A support lemma for the three-by-three parity polytope

Fix a positive first row type. There are four possible second rows. Regard them
as the vertices of a tetrahedron. The three cells of the columns through such a
vertex are edge labels shared by pairs of vertices. A positive compatible
configuration exists by the following elementary inequalities. -/

open Finset
namespace FirstBatch.III.Local

abbrev Pair := Bit × Bit
abbrev Axis := Fin 3

/-- The three nonzero binary linear readouts of a pair. -/
def read (i : Axis) (x : Pair) : Bit :=
  if i = 0 then x.1 else if i = 1 then x.2 else x.1 + x.2

/-- The other pair with the same value of readout `i`. -/
def alt (i : Axis) (x : Pair) : Pair :=
  x + if i = 0 then (0,1) else if i = 1 then (1,0) else (1,1)

theorem read_add : ∀ (i : Axis) (x y : Pair), read i (x+y) = read i x + read i y := by decide

theorem add_alt : ∀ (i : Axis) (x y : Pair), x + alt i y = alt i (x+y) := by decide

theorem alt_ne : ∀ (i : Axis) (x : Pair), alt i x ≠ x := by decide

theorem same_read : ∀ (i : Axis) (x y : Pair),
    read i x = read i y ↔ x = y ∨ x = alt i y := by decide

theorem read_alt : ∀ (i : Axis) (x : Pair), read i (alt i x) = read i x := by decide

theorem read_other : ∀ (i j : Axis) (x : Pair), i ≠ j → read i (alt j x) = read i x + 1 :=
  by decide

private theorem remaining : ∀ (i j k : Axis) (x : Pair),
    i ≠ j → k ≠ i → k ≠ j → alt k (alt i x) = alt j x := by decide

private theorem inc : ∀ i : Axis, i+1 ≠ i := by decide
private theorem dec : ∀ i : Axis, i+2 ≠ i := by decide
private theorem apart : ∀ i : Axis, i+1 ≠ i+2 := by decide

private theorem third : ∀ i j : Axis, i ≠ j → ∃ k : Axis, i ≠ k ∧ j ≠ k := by decide

private theorem sum_axes (f : Axis → ℝ) (i : Axis) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  have he := Equiv.sum_comp (Equiv.addLeft i) f
  rw [Fin.sum_univ_three] at he
  simpa only [Equiv.coe_addLeft,add_zero,add_assoc] using he.symm

theorem pair_total (f : Pair → ℝ) (x : Pair) :
    f x + (∑ i, f (alt i x)) = ∑ y, f y := by
  have he := Equiv.sum_comp (Equiv.addLeft x) f
  rw [Fintype.sum_prod_type, bit_sum, bit_sum, bit_sum] at he
  rw [Fin.sum_univ_three, ← he]
  change f x + (f (x + (0,1)) + f (x + (1,0)) + f (x + (1,1))) =
    f (x + 0) + f (x + (0,1)) + (f (x + (1,0)) + f (x + (1,1)))
  rw [add_zero]
  ring

/-- Necessary local relations, to be derived from the prescribed row and
column distributions. -/
structure EdgeData (R S : Pair → ℝ) (D : Pair → Axis → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ R x ∧ 0 ≤ S x
  surplus : ∀ x, R x + S x < ∑ i, D x i
  row : ∀ x i, D x i ≤ R x + R (alt i x)
  other : ∀ x i, D x i ≤ S x + S (alt i x)
  shared : ∀ x i, D (alt i x) i = D x i
  opposite : ∀ x i j, j ≠ i → 0 < D x i + D (alt j x) i

variable {R S : Pair → ℝ} {D : Pair → Axis → ℝ}

def OpenAt (R S : Pair → ℝ) (D : Pair → Axis → ℝ) (x : Pair) : Prop :=
  0 < R x ∧ 0 < S x ∧ ∀ i, 0 < D x i

namespace EdgeData

variable (E : EdgeData R S D)
include E

/-- Two missing labels at a vertex force a fully supported opposite choice. -/
private theorem two_missing (x : Pair) (i : Axis)
    (hz : ∀ j, j ≠ i → D x j ≤ 0) : OpenAt R S D (alt i x) := by
  have h := E.surplus x
  rw [sum_axes _ i] at h
  have hd : R x + S x < D x i := by
    linarith only [h,hz _ (inc i),hz _ (dec i)]
  obtain ⟨hr,hs⟩ := E.nonneg x
  refine ⟨by linarith [E.row x i], by linarith [E.other x i], ?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    rw [E.shared]
    linarith
  · linarith only [E.opposite x j i (Ne.symm hj), hz j hj]

private theorem next_positive (hn : ∀ x, ¬OpenAt R S D x) (x : Pair) (i : Axis)
    (hi : D x i ≤ 0) (j : Axis) (hji : j ≠ i) : 0 < D x j := by
  apply lt_of_not_ge
  intro hj
  obtain ⟨k,hik,hjk⟩ := third i j hji.symm
  apply hn (alt k x)
  apply E.two_missing x k
  intro l hl
  have he : l = i ∨ l = j :=
    (show ∀ i j k l : Axis, j ≠ i → i ≠ k → j ≠ k → l ≠ k → l = i ∨ l = j by decide)
      i j k l hji hik hjk hl
  rcases he with rfl | rfl <;> assumption

/-- If one edge is missing and no compatible vertex exists, all three edges at
each of the two vertices off that edge are positive. -/
private theorem far_positive (hn : ∀ x, ¬OpenAt R S D x) (x : Pair) (i : Axis)
    (hi : D x i ≤ 0) (j : Axis) (hji : j ≠ i) (k : Axis) : 0 < D (alt j x) k := by
  by_cases hki : k = i
  · subst k
    linarith only [hi,E.opposite x i j hji]
  by_cases hkj : k = j
  · subst k
    rw [E.shared]
    exact E.next_positive hn x i hi j hji
  rw [← E.shared (alt j x) k, remaining j i k x hji hkj hki]
  exact E.next_positive hn (alt i x) i (by rw [E.shared]; exact hi) k hki

private theorem all_edges (hn : ∀ x, ¬OpenAt R S D x) (x : Pair) (i : Axis) :
    0 < D x i := by
  apply lt_of_not_ge
  intro hi
  let u := alt (i+1) x
  let v := alt (i+2) x
  have hu : ∀ j, 0 < D u j := E.far_positive hn x i hi _ (inc i)
  have hv : ∀ j, 0 < D v j := E.far_positive hn x i hi _ (dec i)
  have huv : alt i u = v :=
    remaining _ _ _ _ (apart i) (inc i).symm (dec i).symm
  have hr : 0 < R u + R v := by rw [← huv]; exact (hu i).trans_le (E.row u i)
  have hs : 0 < S u + S v := by rw [← huv]; exact (hu i).trans_le (E.other u i)
  have hx := E.surplus x
  rw [sum_axes _ i] at hx
  have hu' : R u ≤ 0 ∨ S u ≤ 0 := by
    by_contra! he
    exact hn u ⟨he.1,he.2,hu⟩
  have hv' : R v ≤ 0 ∨ S v ≤ 0 := by
    by_contra! he
    exact hn v ⟨he.1,he.2,hv⟩
  unfold u v at *
  rcases hu' with h | h <;> rcases hv' with h' | h' <;>
    linarith only [h,h',hr,hs,hi,hx,E.row x (i+1),E.row x (i+2),E.other x (i+1),E.other x (i+2)]

/-- A compatible choice uses strictly positive mass in each of the required cells. -/
theorem supported : ∃ x, OpenAt R S D x := by
  by_contra hn
  have h : ∀ x, ¬OpenAt R S D x := fun x hx => hn ⟨x,hx⟩
  have hp := E.all_edges h
  have hzero (x) : R x ≤ 0 ∨ S x ≤ 0 := by
    by_contra! he
    exact h x ⟨he.1,he.2,hp x⟩
  let x : Pair := 0
  let u := alt 0 x
  let v := alt 1 x
  have hu : 0 < R x + R u := (hp x 0).trans_le (E.row x 0)
  have hv : 0 < R x + R v := (hp x 1).trans_le (E.row x 1)
  have hu' : 0 < S x + S u := (hp x 0).trans_le (E.other x 0)
  have hv' : 0 < S x + S v := (hp x 1).trans_le (E.other x 1)
  have huv : alt 2 u = v := remaining 0 1 2 x (by decide) (by decide) (by decide)
  have hr : 0 < R u + R v := by rw [← huv]; exact (hp u 2).trans_le (E.row u 2)
  have hs : 0 < S u + S v := by rw [← huv]; exact (hp u 2).trans_le (E.other u 2)
  rcases hzero x with hx | hx <;> rcases hzero u with ha | ha <;>
    rcases hzero v with hb | hb <;> linarith only [hx,ha,hb,hu,hv,hu',hv',hr,hs]

end EdgeData
end FirstBatch.III.Local
