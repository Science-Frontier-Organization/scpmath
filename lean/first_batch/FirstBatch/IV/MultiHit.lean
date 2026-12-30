import FirstBatch.IV.Monomials
import FirstBatch.IV.PowerBounds

/-! # Multiple occupied boxes in one slot

Pay for every point when two or more boxes are occupied in one slot.
The probability of a specified ordered pair of hits factors out of the
remaining cardinality moment. This yields the full quadratic small-rate
factor, even for high powers of the cost.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : Chances ι)
  {A B : Finset ι} {i j : ι} {q : ℝ}

def crowd (S : Finset ι) : ℝ := if 2 ≤ S.card then (S.card:ℝ) else 0

omit [DecidableEq ι] in
lemma crowd_nonneg (S : Finset ι) : 0 ≤ crowd S := by
  unfold crowd
  split <;> positivity

def crowdFactor (k : ℕ) : ℝ := 2^k * ((1+(k:ℝ))^k + 2^k)

lemma crowdFactor_nonneg (k : ℕ) : 0 ≤ crowdFactor k := by unfold crowdFactor; positivity

lemma two_extra (i j : ι) (h : ∑ a ∈ A, (p a:ℝ) ≤ 1) (k : ℕ) :
    (bits p A).avg (fun S => ((insert i (insert j S)).card:ℝ)^k) ≤ crowdFactor k := by
  have he (S : Finset ι) : ((insert i (insert j S)).card:ℝ)^k ≤
      2^k * ((S.card:ℝ)^k + 2^k) := by
    have hs : (insert i (insert j S)).card ≤ S.card + 2 := by
      have := card_insert_le i (insert j S)
      have := card_insert_le j S
      omega
    have h₁ : ((insert i (insert j S)).card:ℝ) ≤ S.card + (2:ℝ) := by exact_mod_cast hs
    refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
    simpa [abs_of_nonneg (show (0:ℝ) ≤ S.card+2 by positivity)]
      using abs_add_pow_le (S.card:ℝ) 2 k
  have hp : 0 ≤ ∑ a ∈ A, (p a:ℝ) := sum_nonneg fun a _ => (p a).property.1
  refine (FiniteLaw.avg_mono _ fun S _ => he S).trans ?_
  rw [FiniteLaw.avg_const_mul,FiniteLaw.avg_add,FiniteLaw.avg_const,crowdFactor]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add ((card_moment p A k).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add h le_rfl) _)) le_rfl

lemma hit_pair_card (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j)
    (h : ∑ a ∈ A, (p a:ℝ) ≤ 1) (k : ℕ) :
    (bits p A).avg (fun S => hit i S * (hit j S * (S.card:ℝ)^k)) ≤
    (p i:ℝ) * ((p j:ℝ) * crowdFactor k) := by
  rw [avg_hit_mul p hi]
  have he (S : Finset ι) : hit j (insert i S) = hit j S := by simp [hit,Ne.symm hne]
  simp_rw [he]
  rw [avg_hit_mul p (mem_erase.mpr ⟨Ne.symm hne,hj⟩)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (two_extra p i j ?_ k) (p j).property.1) (p i).property.1
  refine (sum_le_sum_of_subset_of_nonneg
    ((erase_subset _ _).trans (erase_subset _ _)) ?_).trans h
  exact fun a _ _ => (p a).property.1

lemma crowd_pay {S : Finset ι} (hs : S ⊆ A) {k : ℕ} (hk : 0 < k) :
    crowd S ^ k ≤ ∑ i ∈ A, ∑ j ∈ A.erase i, hit i S * (hit j S * (S.card:ℝ)^k) := by
  have hn (i j : ι) : 0 ≤ hit i S * (hit j S * (S.card:ℝ)^k) :=
    mul_nonneg (hit_nonneg _ _) (mul_nonneg (hit_nonneg _ _) (by positivity))
  unfold crowd
  split
  · next h =>
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h
    refine le_trans ?_ (single_le_sum
      (fun a (_ : a ∈ A) => sum_nonneg fun b (_ : b ∈ A.erase a) => hn a b) (hs hi))
    refine le_trans ?_ (single_le_sum (fun b (_ : b ∈ A.erase i) => hn i b)
      (mem_erase.mpr ⟨Ne.symm hij,hs hj⟩))
    simp [hit,hi,hj]
  · rw [zero_pow hk.ne']
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _

theorem crowd_moment (h : ∑ a ∈ A, (p a:ℝ) ≤ q) (hq : q ≤ 1)
    {k : ℕ} (hk : 0 < k) :
    (bits p A).avg (fun S => crowd S^k) ≤ crowdFactor k * q^2 := by
  have h₀ : 0 ≤ ∑ a ∈ A, (p a:ℝ) := sum_nonneg fun a _ => (p a).property.1
  have h₁ := crowdFactor_nonneg k
  refine (FiniteLaw.avg_mono _ fun S hS => crowd_pay ((bits_atoms p).mp hS) hk).trans ?_
  rw [FiniteLaw.avg_sum _ A
    (fun i S => ∑ j ∈ A.erase i, hit i S * (hit j S * (S.card:ℝ)^k))]
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, (p i:ℝ) * ((p j:ℝ) * crowdFactor k) := by
      refine sum_le_sum fun i hi => ?_
      rw [FiniteLaw.avg_sum _ (A.erase i)
        (fun j S => hit i S * (hit j S * (S.card:ℝ)^k))]
      refine (sum_le_sum fun j hj => hit_pair_card p hi (mem_erase.mp hj).2
        (Ne.symm (mem_erase.mp hj).1) (h.trans hq) k).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ =>
        mul_nonneg (p i).property.1 (mul_nonneg (p j).property.1 h₁)
    _ = crowdFactor k * (∑ a ∈ A, (p a:ℝ))^2 := by
      simp only [← mul_sum,← sum_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h _) h₁

end
end FirstBatch.IV
