import FirstBatch.IV.Monomials

/-! # Add-one influences in finite product spaces

Two uses of the same add-one estimate are formalized here. The first
is a variance lower bound, obtained by projecting onto the occupied-box
indicators. The second compares expectations for two product laws, by
changing the occupation probabilities one at a time.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A T : Finset ι} {i : ι}
  (p : Chances ι)

def influence (A : Finset ι) (f : Finset ι → ℝ) (i : ι) :=
  (bits p (A.erase i)).avg (fun S => f (insert i S) - f S)

def bitVar (i : ι) := (p i:ℝ) * (1 - (p i:ℝ))

omit [DecidableEq ι] in
lemma bitVar_nonneg (i : ι) : 0 ≤ bitVar p i :=
  mul_nonneg (p i).property.1 (sub_nonneg.mpr (p i).property.2)

lemma avg_erase (hi : i ∈ A) (f : Finset ι → ℝ) :
    (bits p A).avg f = (bits p (A.erase i)).avg f + (p i:ℝ) * influence p A f i := by
  unfold influence
  conv_lhs => rw [← insert_erase hi,avg_bits_insert p (not_mem_erase _ _)]
  rw [FiniteLaw.avg_sub]
  ring

lemma avg_bit_change {q : Chances ι} (hi : i ∈ A)
    (h : ∀ j ∈ A, j ≠ i → p j = q j) (f : Finset ι → ℝ) :
    (bits q A).avg f - (bits p A).avg f =
      ((q i:ℝ) - p i) * influence p A f i := by
  have he (g : Finset ι → ℝ) : (bits q (A.erase i)).avg g = (bits p (A.erase i)).avg g :=
    (avg_bits_congr p (fun j hj => h j (mem_erase.mp hj).2 (mem_erase.mp hj).1) g).symm
  rw [avg_erase q hi,avg_erase p hi,he]
  unfold influence
  rw [he]
  ring

lemma cov_hit (hi : i ∈ A) (f : Finset ι → ℝ) :
    (bits p A).cov (hit i) f = bitVar p i * influence p A f i := by
  rw [FiniteLaw.cov_def,avg_hit_mul p hi,avg_hit p hi,avg_erase p hi f]
  unfold bitVar influence
  rw [FiniteLaw.avg_sub]
  ring

def hits (T S : Finset ι) := ∑ j ∈ T, hit j S

lemma influence_hits (hi : i ∈ T) (A : Finset ι) :
    influence p A (hits T) i = 1 := by
  unfold influence
  refine Eq.trans ?_ ((bits p (A.erase i)).avg_const 1)
  apply FiniteLaw.avg_congr
  intro S hS
  have hn : i ∉ S := fun h => not_mem_erase i A ((bits_atoms p).mp hS h)
  unfold hits
  rw [← sum_sub_distrib,sum_eq_single_of_mem i hi]
  · simp [hit,hn]
  · intro j _ hj
    simp [hit,hj]

lemma cov_hits (hT : T ⊆ A) (f : Finset ι → ℝ) :
    (bits p A).cov (hits T) f = ∑ i ∈ T, bitVar p i * influence p A f i := by
  unfold hits
  rw [FiniteLaw.cov_def]
  simp only [sum_mul]
  rw [FiniteLaw.avg_sum _ T (fun i S => hit i S * f S),FiniteLaw.avg_sum _ T hit,
    sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => (FiniteLaw.cov_def _ _ _).symm.trans (cov_hit p (hT hi) f)

lemma var_hits (hT : T ⊆ A) :
    (bits p A).var (hits T) = ∑ i ∈ T, bitVar p i := by
  have h : (bits p A).var (hits T) = (bits p A).cov (hits T) (hits T) := by
    simp [FiniteLaw.var,FiniteLaw.cov,sq]
  rw [h,cov_hits p hT]
  exact sum_congr rfl fun i hi => by rw [influence_hits p hi,mul_one]

theorem var_lower (hT : T ⊆ A) (f : Finset ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ T, δ ≤ influence p A f i) :
    δ^2 * (∑ i ∈ T, bitVar p i) ≤ (bits p A).var f := by
  have hn : 0 ≤ ∑ i ∈ T, bitVar p i := sum_nonneg fun i _ => bitVar_nonneg p i
  have hc : (∑ i ∈ T, bitVar p i) * δ ≤ (bits p A).cov (hits T) f := by
    rw [sum_mul,cov_hits p hT]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (bitVar_nonneg p i)
  have hs := (pow_le_pow_left₀ (mul_nonneg hn hδ) hc 2).trans
    ((bits p A).cov_sq_le (hits T) f)
  rw [var_hits p hT,mul_pow] at hs
  rcases hn.eq_or_lt with he | ht
  · rw [← he,mul_zero]
    exact FiniteLaw.var_nonneg _ _
  · exact le_of_mul_le_mul_left (by linarith) ht

def hybrid (q : Chances ι) (T : Finset ι) : Chances ι := fun j => if j ∈ T then q j else p j

/-- A telescoping comparison with inhomogeneous intermediate laws. -/
theorem tilt_lower {q : Chances ι} (hT : T ⊆ A) (f : Finset ι → ℝ)
    {δ : ℝ} (hq : ∀ i ∈ T, (p i:ℝ) ≤ q i)
    (h : ∀ U ⊆ T, ∀ i ∈ T, δ ≤ influence (hybrid p q U) A f i) :
    (∑ i ∈ T, ((q i:ℝ) - p i)) * δ ≤
      (bits (hybrid p q T) A).avg f - (bits p A).avg f := by
  have aux (U : Finset ι) (hu : U ⊆ T) :
      (∑ i ∈ U, ((q i:ℝ) - p i)) * δ ≤
        (bits (hybrid p q U) A).avg f - (bits p A).avg f := by
    induction U using Finset.induction_on with
    | empty => simp [show hybrid p q ∅ = p by funext i; simp [hybrid]]
    | @insert i U hi ih =>
      obtain ⟨hit,hu'⟩ := insert_subset_iff.mp hu
      have h₁ := avg_bit_change (hybrid p q U) (q := hybrid p q (insert i U))
        (hT hit) (fun j _ hj => by simp [hybrid,hj]) f
      rw [show hybrid p q (insert i U) i = q i by simp [hybrid],
        show hybrid p q U i = p i by simp [hybrid,hi]] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (h U hu' i hit) (sub_nonneg.mpr (hq i hit))
      rw [sum_insert hi,add_mul]
      linarith [ih hu']
  exact aux T (Subset.refl _)

end
end FirstBatch.IV
