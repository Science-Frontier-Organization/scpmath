import FirstBatch.IV.Collision

/-! # Incidence intensities and deletion of all colliding labels -/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι κ : Type*} [DecidableEq κ] (ends : ι → Finset κ)
  (p : Chances ι) (A : Finset ι)

def touch (i j : ι) : Prop := i ≠ j ∧ ∃ k ∈ ends i, k ∈ ends j

def intensity (k : κ) := ∑ i ∈ A, if k ∈ ends i then (p i:ℝ) else 0

omit [DecidableEq κ] in
lemma touch_symm : Symmetric (touch ends) := by
  rintro i j ⟨hne,k,hki,hkj⟩
  exact ⟨hne.symm,k,hkj,hki⟩

omit [DecidableEq κ] in
lemma touch_irrefl : Irreflexive (touch ends) := fun _ h => h.1 rfl

lemma intensity_nonneg (k : κ) : 0 ≤ intensity ends p A k := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact (p i).property.1
  · exact le_rfl

lemma row_touch_le (i : ι) :
    edgeDegree (touch ends) A (fun j => p j) i ≤
      ∑ k ∈ ends i, intensity ends p A k := by
  unfold edgeDegree intensity
  rw [sum_comm (s := ends i)]
  apply sum_le_sum
  intro j _
  have h (k) (_ : k ∈ ends i) : 0 ≤ if k ∈ ends j then (p j:ℝ) else 0 := by
    split
    · exact (p j).property.1
    · exact le_rfl
  split
  · next hh =>
    obtain ⟨k,hk,hk'⟩ := hh.2
    exact (if_pos hk').symm.le.trans (single_le_sum h hk)
  · exact sum_nonneg h

lemma joint_touch_le {K : Finset κ} (he : ∀ i ∈ A, ends i ⊆ K) :
    joint (touch ends) A (fun i => p i) (fun i => p i) ≤
      ∑ k ∈ K, (intensity ends p A k)^2 := by
  calc
    _ ≤ ∑ i ∈ A, (p i:ℝ) * (∑ k ∈ ends i, intensity ends p A k) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row_touch_le ends p A i)
        (p i).property.1
    _ = ∑ i ∈ A, ∑ k ∈ K,
        (if k ∈ ends i then (p i:ℝ) else 0) * intensity ends p A k := by
      refine sum_congr rfl fun i hi => ?_
      simp only [ite_mul,zero_mul, ← sum_filter, ← mul_sum]
      have h : K.filter (· ∈ ends i) = ends i := by
        ext k
        simp only [mem_filter]
        exact and_iff_right_of_imp fun h => he i hi h
      rw [h]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by rw [← sum_mul,sq]; rfl

variable [DecidableEq ι]

/-- Endpoint version of the collision estimate, for the occupied-cell
model. The two intensity assumptions are deterministic sums. -/
theorem endpoint_moment {K : Finset κ} (he : ∀ i ∈ A, ends i ⊆ K)
    (hc : ∀ i ∈ A, (ends i).card ≤ 2)
    {m D : ℝ} (hd : 0 ≤ D)
    (hD : ∀ k ∈ K, intensity ends p A k ≤ D)
    (hM : ∑ k ∈ K, (intensity ends p A k)^2 ≤ m) (a : ℕ) :
    (bits p A).avg (fun S => (collisions (touch ends) S)^a) ≤
      (m + 4*a*(2*D) + 4*(a:ℝ)^2)^a := by
  have hm := (sum_nonneg (fun k (_ : k ∈ K) => sq_nonneg (intensity ends p A k))).trans hM
  apply collision_moment p _ A (touch_symm ends) (touch_irrefl ends) hm
    (by positivity) _ ((joint_touch_le ends p A he).trans hM)
  intro i hi
  refine (row_touch_le ends p A i).trans ?_
  calc
    _ ≤ ∑ _k ∈ ends i, D := sum_le_sum fun k hk => hD k (he i hi hk)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc i hi) hd

def damaged (R : ι → ι → Prop) (S : Finset ι) :=
  ((S ×ˢ S).filter (fun z => R z.1 z.2)).image Prod.fst

lemma mem_damaged {R : ι → ι → Prop} {S : Finset ι} {i : ι} :
    i ∈ damaged R S ↔ i ∈ S ∧ ∃ j ∈ S, R i j := by
  simp [damaged,Prod.exists, and_assoc]
  constructor
  · rintro ⟨a,ha,j,hj,h,rfl⟩
    exact ⟨ha,j,hj,h⟩
  · rintro ⟨hi,j,hj,h⟩
    exact ⟨i,hi,j,hj,h,rfl⟩

lemma damaged_le (R : ι → ι → Prop) (S : Finset ι) :
    ((damaged R S).card:ℝ) ≤ collisions R S := by
  unfold collisions damaged
  exact_mod_cast card_image_le

lemma undamaged {R : ι → ι → Prop} {S : Finset ι} {i j : ι}
    (hi : i ∈ S \ damaged R S) (hj : j ∈ S) : ¬ R i j := fun h =>
  (mem_sdiff.mp hi).2 (mem_damaged.mpr ⟨(mem_sdiff.mp hi).1,j,hj,h⟩)

end
end FirstBatch.IV
