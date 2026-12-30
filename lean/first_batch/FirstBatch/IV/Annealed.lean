import FirstBatch.IV.Rates

/-! # First moment of the pack count

Summing over the rightmost occupied interval first gives a discrete
Volterra equation for the expected count. Its exponential supersolution
has rate exactly one in physical units, uniformly in the mesh.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable {M l r n : ℕ} {S : Config} {e : Edge}

lemma right_endpoint (hs : S ⊆ window l r) (he : e ∈ window l r) :
    rightOf arc S (arc e).hi = S ∩ window (e.2+1) r := by
  have he' := mem_window.mp he
  ext i
  simp only [rightOf,arc,mem_filter,mem_inter,mem_window]
  refine and_congr_right fun hi => ?_
  have hi' := mem_window.mp (hs hi)
  omega

lemma Z_recurrence (hs : S ⊆ window 0 (n+1)) :
    Z S = Z (S ∩ window 0 n) +
      ∑ e ∈ bridge 0 n (n+1), hit e S * Z (S ∩ window 0 e.1) := by
  have he : ∑ e ∈ bridge 0 n (n+1), hit e S * Z (S ∩ window 0 e.1) =
      ∑ e ∈ crosses arc S (2*n), Z (S ∩ window 0 e.1) := by
    rw [crosses_eq hs,
      show S ∩ bridge 0 n (n+1) = (bridge 0 n (n+1)).filter (· ∈ S) by
        ext; simp [and_comm],sum_filter]
    simp [hit,ite_mul]
  rw [he]
  unfold Z
  conv_lhs => rw [cut_count arc S (2*n)]
  have h₁ : window n (n+1) = ∅ := window_empty le_rfl
  rw [left_eq hs n,right_eq hs n,h₁,inter_empty,countPacks_empty,mul_one,
    Nat.cast_add,Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := hs (mem_filter.mp hi).1
  rw [crosses_eq hs] at hi
  have h := mem_bridge.mp (mem_inter.mp hi).2
  rw [show (arc i).lo = 2*i.1 from rfl,left_eq hs i.1,right_endpoint hs hi',
    window_empty (show n+1 ≤ i.2+1+1 by omega),inter_empty,countPacks_empty,mul_one]

def annealed (M n : ℕ) := (bits (base M) (window 0 n)).avg Z

lemma annealed_nonneg (M n : ℕ) : 0 ≤ annealed M n :=
  FiniteLaw.avg_nonneg _ fun _ _ => (Z_pos _).le

lemma annealed_zero (M : ℕ) : annealed M 0 = 1 := by
  rw [annealed,window_empty (by norm_num),avg_bits_empty]
  simp [Z]

lemma annealed_recurrence (M n : ℕ) :
    annealed M (n+1) = annealed M n +
      (occupiedProb (1/(M:ℝ)^2):ℝ) * ∑ i ∈ range n, annealed M i := by
  have h : annealed M (n+1) = (bits (base M) (window 0 (n+1))).avg
      (fun S => Z (S ∩ window 0 n) +
        ∑ e ∈ bridge 0 n (n+1), hit e S * Z (S ∩ window 0 e.1)) :=
    FiniteLaw.avg_congr _ fun _ hs => Z_recurrence ((bits_atoms _).mp hs)
  rw [h,FiniteLaw.avg_add,avg_bits_restrict _ (window_mono le_rfl (Nat.le_succ n)),
    FiniteLaw.avg_sum _ _ (fun e S => hit e S * Z (S ∩ window 0 e.1))]
  congr 1
  calc
    _ = ∑ e ∈ bridge 0 n (n+1), (base M e:ℝ) * annealed M e.1 := by
      refine sum_congr rfl fun e he => ?_
      have he' := mem_bridge.mp he
      exact avg_hit_independent _ (bridge_subset _ _ _ he)
        (window_mono le_rfl (by omega)) (by rw [mem_window]; omega) Z
    _ = _ := by
      rw [bridge,sum_product,Nat.Ico_zero_eq_range,mul_sum]
      simp [base]

lemma exp_step (M n : ℕ) :
    Real.exp (n/(M:ℝ)) * (1 + 1/M) ≤ Real.exp ((↑(n+1:ℕ):ℝ)/M) := by
  rw [Nat.cast_add,Nat.cast_one,add_div,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1/M)]) (by positivity)

lemma annealed_induct (hM : 0 < M) (n : ℕ) :
    annealed M n ≤ Real.exp (n/(M:ℝ)) ∧
    ∑ i ∈ range n, annealed M i ≤ (M:ℝ) * Real.exp (n/(M:ℝ)) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  induction n with
  | zero => simp [annealed_zero]
  | succ n ih =>
    constructor
    · rw [annealed_recurrence]
      refine le_trans ?_ (exp_step M n)
      calc
        _ ≤ Real.exp (n/(M:ℝ)) + 1/(M:ℝ)^2 * (M * Real.exp (n/(M:ℝ))) :=
          add_le_add ih.1 (mul_le_mul (occupiedProb_le (by positivity)) ih.2
            (sum_nonneg fun _ _ => annealed_nonneg _ _) (by positivity))
        _ = _ := by field_simp; ring
    · rw [sum_range_succ]
      refine (add_le_add ih.2 ih.1).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_step M n) hm.le)
      exact le_of_eq (by field_simp; ring)

theorem annealed_le (hM : 0 < M) (n : ℕ) :
    (law M n).avg Z ≤ Real.exp n := by
  have h := (annealed_induct hM (n*M)).1
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity : (M:ℝ) ≠ 0)] at h
  exact h

lemma exp_F (S : Config) : Real.exp (F S) = Z S := Real.exp_log (Z_pos S)

end
end FirstBatch.IV.Grid
