import FirstBatch.IV.Influence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Entropy comparison for finite products

This section uses only finite sums. The probability change
`q = p + ε p (1-p)` on a strip costs at most `ε² p (1-p)` per site.
The resulting strict loss in mean log growth holds uniformly as the
number of sites varies.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι : Type*} {A T : Finset ι} {i : ι} {p q : Chances ι}

def InteriorProb (p : Chances ι) := ∀ i, (0:ℝ) < p i ∧ (p i:ℝ) < 1

def entropy (p q : Chances ι) (i : ι) :=
  (q i:ℝ) * Real.log ((q i:ℝ)/p i) +
  (1-(q i:ℝ)) * Real.log ((1-(q i:ℝ))/(1-(p i:ℝ)))

def score [DecidableEq ι] (p q : Chances ι) (i : ι) (S : Finset ι) :=
  if i ∈ S then Real.log ((q i:ℝ)/p i)
  else Real.log ((1-(q i:ℝ))/(1-(p i:ℝ)))

lemma entropy_bump (hp : InteriorProb p) (hq : InteriorProb q) {ε : ℝ}
    (he : (q i:ℝ) = p i + ε * bitVar p i) :
    entropy p q i ≤ ε^2 * bitVar p i := by
  obtain ⟨hp₁,hp₂⟩ := hp i
  obtain ⟨hq₁,hq₂⟩ := hq i
  have h : 0 < 1-(p i:ℝ) := by linarith
  have h' : 0 < 1-(q i:ℝ) := by linarith
  unfold entropy
  calc
    _ ≤ (q i:ℝ) * ((q i:ℝ)/p i - 1) +
        (1-(q i:ℝ)) * ((1-(q i:ℝ))/(1-(p i:ℝ)) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (div_pos hq₁ hp₁)) hq₁.le) (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (div_pos h' h)) h'.le)
    _ = _ := by
      rw [he]
      unfold bitVar
      field_simp
      ring

variable [DecidableEq ι]

lemma score_mean (p q : Chances ι) (hi : i ∈ A) :
    (bits q A).avg (score p q i) = entropy p q i := by
  have h (S : Finset ι) : score p q i S =
      hit i S * Real.log ((q i:ℝ)/p i) +
      (1-hit i S) * Real.log ((1-(q i:ℝ))/(1-(p i:ℝ))) := by
    by_cases hi' : i ∈ S <;> simp [hit,score,hi']
  simp_rw [show score p q i = _ from funext h]
  rw [FiniteLaw.avg_add,FiniteLaw.avg_mul_const,FiniteLaw.avg_mul_const,FiniteLaw.avg_sub,
    FiniteLaw.avg_const,avg_hit q hi]
  rfl

lemma score_change (hp : InteriorProb p) (hq : InteriorProb q) (A S : Finset ι) :
    bitMass q A S * Real.exp (-(∑ i ∈ A, score p q i S)) = bitMass p A S := by
  rw [← sum_neg_distrib,Real.exp_sum,bitMass,bitMass,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨hp₁,hp₂⟩ := hp i
  obtain ⟨hq₁,hq₂⟩ := hq i
  by_cases hi : i ∈ S
  · rw [if_pos hi,if_pos hi,score,if_pos hi,Real.exp_neg,Real.exp_log (div_pos hq₁ hp₁)]
    field_simp
  · have h : 0 < 1-(p i:ℝ) := by linarith
    have h' : 0 < 1-(q i:ℝ) := by linarith
    rw [if_neg hi,if_neg hi,score,if_neg hi,Real.exp_neg,Real.exp_log (div_pos h' h)]
    field_simp

theorem entropy_bound (hp : InteriorProb p) (hq : InteriorProb q)
    (f : Finset ι → ℝ) (t : ℝ) (h : (bits p A).avg (fun S => Real.exp (f S)) ≤ Real.exp t) :
    (bits q A).avg f - ∑ i ∈ A, entropy p q i ≤ t := by
  let L (S) := ∑ i ∈ A, score p q i S
  have hL : (bits q A).avg L = ∑ i ∈ A, entropy p q i := by
    unfold L
    rw [FiniteLaw.avg_sum _ _ (score p q)]
    exact sum_congr rfl fun i hi => score_mean p q hi
  have h₁ : (bits q A).avg (fun S => Real.exp (f S - L S - t)) =
      (bits p A).avg (fun S => Real.exp (f S)) / Real.exp t := by
    rw [← FiniteLaw.avg_div]
    unfold FiniteLaw.avg
    refine sum_congr rfl fun S _ => ?_
    dsimp only
    rw [Real.exp_sub,sub_eq_add_neg,Real.exp_add]
    change bitMass q A S * _ = bitMass p A S * _
    rw [← score_change hp hq A S]
    unfold L
    ring
  have h₂ : (bits q A).avg (fun S => f S - L S - t + 1) ≤ 1 := by
    refine (FiniteLaw.avg_mono _ fun S _ => Real.add_one_le_exp (f S - L S - t)).trans ?_
    rw [h₁,div_le_iff₀ (Real.exp_pos t),one_mul]
    exact h
  rw [FiniteLaw.avg_add,FiniteLaw.avg_sub,FiniteLaw.avg_sub,FiniteLaw.avg_const,
    FiniteLaw.avg_const,hL] at h₂
  linarith

end
end FirstBatch.IV
