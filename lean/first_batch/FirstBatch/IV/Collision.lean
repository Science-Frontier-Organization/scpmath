import FirstBatch.IV.Monomials

/-! # Collision moments for occupied boxes

An ordered pair of distinct boxes with a common endpoint contributes
one collision.  For a symmetric relation we use the maximum expected
weighted degree `D` and the expected number of ordered collisions `m`.
For every integer `a`, the raw moment is bounded by
`(m + 4*a*D + 4*a^2)^a`.  This also works for unequal box sizes.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι : Type*} (p : Chances ι) (R : ι → ι → Prop) (A : Finset ι)

/-- Weighted degree of a vertex. -/
def edgeDegree (w : ι → ℝ) (i : ι) := ∑ j ∈ A, if R i j then w j else 0

def joint (v w : ι → ℝ) := ∑ i ∈ A, v i * edgeDegree R A w i

lemma joint_eq (v w : ι → ℝ) :
    joint R A v w = ∑ i ∈ A, ∑ j ∈ A, if R i j then v i * w j else 0 := by
  simp [joint, edgeDegree, mul_sum, mul_ite]

lemma joint_symm (hs : Symmetric R) (v w : ι → ℝ) :
    joint R A v w = joint R A w v := by
  rw [joint_eq, joint_eq, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show R j i ↔ R i j from ⟨fun h => hs h, fun h => hs h⟩, mul_comm]

lemma row_nonneg {w : ι → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) (i : ι) : 0 ≤ edgeDegree R A w i := by
  refine sum_nonneg fun j hj => ?_
  split
  · exact hw j hj
  · exact le_rfl

variable [DecidableEq ι]

lemma row_forced_le (U : Finset ι) (i : ι) :
    edgeDegree R A (forced p U) i ≤ edgeDegree R A (fun j => p j) i + U.card := by
  simpa [edgeDegree,sum_filter] using sum_forced_le p (A.filter (R i)) U

lemma weighted_forced_le {U : Finset ι} (hu : U ⊆ A)
    {D : ℝ} {w : ι → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) (hD : ∀ i ∈ A, w i ≤ D) :
    ∑ i ∈ A, forced p U i * w i ≤
      ∑ i ∈ A, (p i:ℝ) * w i + U.card * D := by
  rw [← sum_hit hu, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : i ∈ U
  · simp only [forced,hit,if_pos h,one_mul]
    exact (hD i hi).trans (le_add_of_nonneg_left (mul_nonneg (p i).property.1 (hw i hi)))
  · simp [forced,hit,h]

lemma joint_forced_le (hs : Symmetric R) {U : Finset ι} (hu : U ⊆ A)
    {D : ℝ} (hD : ∀ i ∈ A, edgeDegree R A (fun j => p j) i ≤ D) :
    joint R A (forced p U) (forced p U) ≤
      joint R A (fun i => p i) (fun i => p i) + 2 * U.card * D + (U.card:ℝ)^2 := by
  let v : ι → ℝ := fun i => p i
  have h₁ (i) (hi : i ∈ A) : edgeDegree R A (forced p U) i ≤ D + U.card :=
    (row_forced_le p R A U i).trans (add_le_add (hD i hi) le_rfl)
  calc
    _ ≤ joint R A v (forced p U) + U.card * (D + U.card) :=
      weighted_forced_le p A hu
        (fun i _ => row_nonneg R A (fun j _ => forced_nonneg p U j) i) h₁
    _ = joint R A (forced p U) v + U.card * (D + U.card) := by
      rw [joint_symm R A hs v]
    _ ≤ (joint R A v v + U.card * D) + U.card * (D + U.card) := by
      gcongr
      exact weighted_forced_le p A hu
        (fun i _ => row_nonneg R A (fun j _ => (p j).property.1) i) hD
    _ = _ := by dsimp [v]; ring

/-- Number of ordered pairs in the given relation. -/
def collisions (S : Finset ι) : ℝ :=
  (((S ×ˢ S).filter (fun z => R z.1 z.2)).card : ℝ)

lemma collisions_patterns {S : Finset ι} (hS : S ⊆ A) :
    collisions R S = patterns (A ×ˢ A) (fun z => {z.1, z.2})
      (fun z => if R z.1 z.2 then 1 else 0) S := by
  rw [collisions, patterns]
  rw [← sum_hit (A := A ×ˢ A) ((filter_subset _ _).trans (product_subset_product hS hS))]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : R z.1 z.2
  · simp [hit,allHit,h,insert_subset_iff]
  · simp [hit,h]

lemma pair_sum (hi : Irreflexive R) (w : ι → ℝ) :
    (∑ z ∈ A ×ˢ A, (if R z.1 z.2 then (1:ℝ) else 0) *
      (∏ i ∈ ({z.1, z.2} : Finset ι), w i)) = joint R A w w := by
  rw [sum_product,joint_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · have hn : i ≠ j := by rintro rfl; exact hi i h
    simp [h,hn]
  · simp [h]

theorem collision_moment (hs : Symmetric R) (hi : Irreflexive R)
    {m D : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ D)
    (hD : ∀ i ∈ A, edgeDegree R A (fun j => p j) i ≤ D)
    (hM : joint R A (fun j => p j) (fun j => p j) ≤ m) (a : ℕ) :
    (bits p A).avg (fun S => (collisions R S)^a) ≤
      (m + 4*a*D + 4*(a:ℝ)^2)^a := by
  have h := patterns_moment p (A := A) (J := A ×ˢ A)
    (parts := fun z => {z.1,z.2}) (w := fun z => if R z.1 z.2 then 1 else 0)
    (a := a) (d := 2) (M := m + 4*a*D + 4*(a:ℝ)^2) (by positivity)
    (by intro z _; dsimp; split <;> norm_num)
    (by intro z hz; simpa [insert_subset_iff] using mem_product.mp hz)
    (by
      intro z _
      by_cases h : z.1 = z.2
      · simp [h]
      · simp [h])
    (by
      intro U hu hu'
      rw [pair_sum R A hi]
      have h' : (U.card:ℝ) ≤ a*2 := by exact_mod_cast hu'
      refine (joint_forced_le p R A hs hu hD).trans ?_
      calc
        _ ≤ m + 2*(a*2)*D + ((a:ℝ)*2)^2 := by gcongr
        _ = _ := by ring)
  refine le_trans ?_ h
  exact FiniteLaw.avg_mono _ fun S hS => le_of_eq
    (congrArg (· ^ a) (collisions_patterns R A ((bits_atoms p).mp hS)))

end
end FirstBatch.IV
