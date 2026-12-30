import FirstBatch.IV.CouplingBound
import FirstBatch.IV.Scale

/-! # Cutoff and polylogarithmic moments for the all-prefix coupling -/

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid

lemma discounted (d n : ℕ) :
    ((n:ℝ)+2)^d * (3/4)^depth n ≤ Real.exp ((d:ℝ)^2) := by
  have hx : 0 < (n:ℝ) + 2 := by positivity
  have hy : 0 < (3:ℝ)/4 := by norm_num
  have h₁ : Real.log (3/4) ≤ -(1/4) := by linarith [Real.log_le_sub_one_of_pos hy]
  have h₂ : Real.log (n+2) ^ 2 ≤ (depth n:ℝ) := Nat.le_ceil _
  calc
    _ = Real.exp (d * Real.log (n+2) + depth n * Real.log (3/4)) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hx,Real.exp_log hy]
    _ ≤ Real.exp ((d:ℝ)^2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (Real.log (n+2) - 2*d),
        mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (depth n))]

lemma Bound.discount {d : ℕ} {f : ℕ → ℝ} (h : Bound sizeScale d f) (k : ℕ) :
    Bound logScale k (fun n => f n * (3/4)^depth n) := by
  obtain ⟨C,hC,h⟩ := h
  refine (Bound.const _ _ (mul_nonneg hC (Real.exp_pos ((d:ℝ)^2)).le)).of_le
    (fun n => mul_nonneg (h n).1 (by positivity)) (fun n => ?_)
  refine (mul_le_mul_of_nonneg_right (h n).2 (by positivity : 0 ≤ (3/4:ℝ)^depth n)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (discounted d n) hC

lemma Bound.join {s : Scale} {l : ℕ} {f g : ℕ → ℝ}
    (h : Bound s l f) (h' : Bound s l g) (k : ℕ) :
    Bound s l (fun n => combine k (f n) (g n)) := (h.add h').left (by positivity)

lemma square_bound (b : ℕ) : Bound logScale 1 (squareBound b) := by
  unfold squareBound
  exact ((Bound.const _ _ (c := 4*(b:ℝ)) (by positivity)).add
    (logSize_bound.left (Nat.cast_nonneg b))).add (Bound.const _ _ (by norm_num))

lemma extra_bound (b : ℕ) :
    Bound logScale 5 (fun n => extraBound n (rangeLimit b n)) :=
  ((((rangeLimit_bound b).pow 2).div (c := 4) (by norm_num)).mul logSize_bound).add
    (Bound.const _ _ (by norm_num))

lemma radius_bound (b : ℕ) :
    Bound logScale 2 (fun n => radius b (rangeLimit b n)) :=
  (((rangeLimit_bound b).left (c := 2) (by norm_num)).add
    (Bound.const _ _ (width_nonneg b 0))).add (Bound.const _ _ zero_le_one)

lemma local_bound (b : ℕ) :
    Bound logScale 2 (fun n => localBound b (rangeLimit b n)) :=
  (radius_bound b).left (mul_nonneg (by norm_num) (add_nonneg (width_nonneg _ _) zero_le_one))

lemma quadratic_bound (b : ℕ) :
    Bound logScale 5 (fun n => quadratic b n (rangeLimit b n)) :=
  (((radius_bound b).left (c := 2) (by norm_num)).pow 2).mul (square_bound b)

lemma fine_bound (b k : ℕ) :
    Bound logScale (5*k) (fun n => fineBound b n (rangeLimit b n) k) := by
  have A := (((local_bound b).left (c := 2) (by norm_num)).left
    (c := 4*(k:ℝ)) (by positivity)).widen (l := 5) (by decide)
  have B := ((quadratic_bound b).add A).add
    (Bound.const _ _ (c := 4*(k:ℝ)^2) (by positivity))
  exact (B.pow k).left (by positivity)

lemma rate_bound (b : ℕ) :
    Bound logScale 5 (fun n => (rangeLimit b n)^2*(1+Real.log (n+1))) :=
  ((rangeLimit_bound b).pow 2).mul logSize_bound

lemma repeat_bound (b k : ℕ) :
    Bound logScale (5*k) (fun n => repeatBound k b n (rangeLimit b n)) := by
  have A := ((rate_bound b).left (Nat.cast_nonneg b)).add
    (Bound.const _ _ (c := 4*(k:ℝ)*(2*b)) (by positivity))
  exact (A.add (Bound.const _ _ (c := 4*(k:ℝ)^2) (by positivity))).pow k

lemma error_bound (b k : ℕ) :
    Bound logScale (5*k) (fun n => errorBound k n (rangeLimit b n)) := by
  have A := (Bound.const _ _ (c := 1) zero_le_one).add
    ((rate_bound b).left (costMax_nonneg k))
  exact (A.pow k).left (FiniteLaw.sumFactor_nonneg k)

theorem total_bound (b k : ℕ) :
    Bound logScale (5*k) (fun n => totalBound b n (depth n) k) := by
  have A := (((size_bound.right (Nat.cast_nonneg b)).mul
    (size_succ_bound.pow 2)).pow k).discount (5*k)
  have B := (((((horizon_bound b).mul (mesh_bound b)).pow 2).mul
    (size_succ_bound.pow 2)).pow k).discount (5*k)
  have C := error_bound b k
  have D := (repeat_bound b k).left (c := (2:ℝ)^k) (by positivity)
  have E := ((extra_bound b).add (Bound.const _ _ (Nat.cast_nonneg k))).pow k
  have F := (((square_bound b).widen (l := 5) (by decide)).add
    (Bound.const _ _ (Nat.cast_nonneg k))).pow k
  exact ((A.join B k).join (C.join D k) k).join ((E.join F k).join (fine_bound b k) k) k

variable {b n : ℕ}

lemma rangeLimit_nonneg (b n : ℕ) : 0 ≤ rangeLimit b n := cutoff_nonneg _ _

/-- One joint law for all integer moments, and for every prefix through row n. -/
theorem coupling_polylog (hb : 0 < b) :
    ∃ Q : ℕ → FiniteLaw (Joint b),
      (∀ n, ∃ P : FiniteLaw (State b), Coupling n (rangeLimit b n) P (Q n)) ∧
      (∀ n, ∀ z ∈ (Q n).atoms, ∀ m ≤ n,
        |L (path z.x) m - observed b n z.fine m| ≤ totalError n (rangeLimit b n) z) ∧
      ∀ k : ℕ, 0 < k → Bound logScale (5*k)
        (fun n => (Q n).avg (fun z => totalError n (rangeLimit b n) z ^ k)) := by
  choose P Q h using fun n => coupling_exists hb n (rangeLimit b n)
  refine ⟨Q,fun n => ⟨P n,h n⟩,?_,?_⟩
  · exact fun n z hz _ hm => all_prefix hb (rangeLimit_nonneg _ _) ((h n).support z hz) hm
  · intro k hk
    refine (total_bound b k).of_le (fun n => ?_) (fun n => (h n).total_moment hb hk)
    exact (Q n).avg_nonneg fun _ _ => pow_nonneg (totalError_nonneg _ _ _) _

end
end FirstBatch.IV.ClockGrid
