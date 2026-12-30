import FirstBatch.IV.WindowTail
import FirstBatch.IV.PointerBridge

/-! # Simultaneous omission probabilities on the discrete side -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section
open ClockGrid Slot

variable {b n r s a u : ℕ} {P : FiniteLaw (State b)} {R : ℝ}

lemma edge_pos (hr : 0 < r) : 0 < edge r := by unfold edge; positivity

lemma edge_sum (hr : 0 < r) :
    3 ≤ ∑ i ∈ Ico (edge r) (edge (r+1)), ((i:ℝ)-edge r)/edge (r+1) := by
  have hu : 0 < (edge (r+1):ℝ) := by exact_mod_cast edge_pos (Nat.succ_pos r)
  have hh : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [← sum_div,arithmetic_sum (edge_strict (Nat.lt_succ_self r)).le,le_div_iff₀ hu]
  unfold edge
  push_cast
  nlinarith

lemma miss_prob (hr : 0 < r) :
    ∏ i ∈ Ico (edge r) (edge (r+1)), (edge r:ℝ)/i ≤ 1/4 := by
  let a := edge r
  let u := edge (r+1)
  calc
    _ ≤ ∏ i ∈ Ico a u, Real.exp (-(((i:ℝ)-a)/u)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro i hi
      obtain ⟨hai,hiu⟩ := mem_Ico.mp hi
      have hi : 0 < (i:ℝ) := by exact_mod_cast (edge_pos hr).trans_le hai
      have h₁ : ((i:ℝ)-a)/u ≤ ((i:ℝ)-a)/i :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hai)) hi
          (by exact_mod_cast hiu.le)
      have h₂ : ((i:ℝ)-a)/i = 1-a/i := by rw [sub_div,div_self hi.ne']
      change (a:ℝ)/i ≤ _
      linarith [Real.add_one_le_exp (-(((i:ℝ)-a)/u))]
    _ ≤ Real.exp (-3) := by
      rw [← Real.exp_sum,sum_neg_distrib,Real.exp_le_exp]
      exact neg_le_neg (edge_sum hr)
    _ ≤ 1/4 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 3])

def allTests (hb : 0 < b) (T : Finset ℕ) (x : State b) :=
  ∏ r ∈ T, testBlock hb (edge r) (edge (r+1)) x

lemma allTests_nonneg (hb : 0 < b) (T : Finset ℕ) (x : State b) : 0 ≤ allTests hb T x :=
  prod_nonneg fun _ _ => test_nonneg _ _ _ _

lemma tests_dep (hb : 0 < b) {T : Finset ℕ} (ht : ∀ r ∈ T, 0 < r)
    (hu : ∀ r ∈ T, edge (r+1) ≤ n) (ha : ∀ r ∈ T, a ≤ edge r) (x y : State b)
    (he : ∀ s ∈ slots b n, a ≤ s.1+1 → x s = y s) :
    allTests hb T x = allTests hb T y := by
  refine prod_congr rfl fun r hr => prod_congr rfl fun i hi => ?_
  have hv := first_valid hb hi (hu r hr) (edge_pos (ht r hr))
  have h₁ := (mem_Ico.mp hi).1
  have h₂ : a ≤ (first hb i).1+1 := by
    rw [first_row hb ((edge_pos (ht r hr)).trans_le h₁)]
    exact (ha r hr).trans h₁
  rw [he _ hv h₂]

theorem tests_prob (h : Coupled b n R P) (hb : 0 < b) (T : Finset ℕ)
    (ht : ∀ r ∈ T, 0 < r) (hu : ∀ r ∈ T, edge (r+1) ≤ n) :
    P.avg (allTests hb T) ≤ (1/4:ℝ)^T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|H
    · unfold allTests
      simp
    let r := T.min' H
    have hr : r ∈ T := T.min'_mem H
    let U := T.erase r
    have hs : U ⊆ T := erase_subset _ _
    have ha (j : ℕ) (hj : j ∈ U) : edge (r+1) ≤ edge j := by
      have h₁ : r ≤ j := T.min'_le j (hs hj)
      have h₂ : j ≠ r := (mem_erase.mp hj).1
      exact edge_strict.monotone (by omega)
    have ht' (j : ℕ) (hj : j ∈ U) := ht j (hs hj)
    have hu' (j : ℕ) (hj : j ∈ U) := hu j (hs hj)
    have hw := test_factor h hb (edge_pos (ht r hr)) (hu r hr) (allTests hb U)
      (tests_dep hb ht' hu' ha)
    have he : allTests hb T = fun x =>
        testBlock hb (edge r) (edge (r+1)) x * allTests hb U x := by
      funext x
      exact (mul_prod_erase _ _ hr).symm
    have hc : T.card = U.card + 1 := (card_erase_add_one hr).symm
    rw [he,hw,hc,pow_succ']
    exact mul_le_mul (miss_prob (ht r hr)) (ih U (erase_ssubset hr) ht' hu')
      (P.avg_nonneg fun _ _ => allTests_nonneg _ _ _) (by norm_num)

end
end FirstBatch.IV.Windows
