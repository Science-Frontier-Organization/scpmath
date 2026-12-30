import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite probability calculations for discretized interval configurations

All expectations in this part of the proof are finite sums. The representation
keeps labels even if some configurations have zero mass.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

structure FiniteLaw (Ω : Type*) where
  atoms : Finset Ω
  mass : Ω → ℝ
  nonneg : ∀ ω ∈ atoms, 0 ≤ mass ω
  total : ∑ ω ∈ atoms, mass ω = 1

namespace FiniteLaw

variable {Ω Γ ι : Type*} (P : FiniteLaw Ω)

def avg (X : Ω → ℝ) : ℝ := ∑ ω ∈ P.atoms, P.mass ω * X ω
def prob (E : Ω → Prop) := P.avg fun ω => if E ω then 1 else 0
def centered (X : Ω → ℝ) (ω : Ω) := X ω - P.avg X
def var (X : Ω → ℝ) := P.avg fun ω => (P.centered X ω)^2
def cov (X Y : Ω → ℝ) := P.avg fun ω => P.centered X ω * P.centered Y ω

variable {X Y Z : Ω → ℝ}

lemma avg_congr (h : ∀ ω ∈ P.atoms, X ω = Y ω) : P.avg X = P.avg Y :=
  sum_congr rfl fun ω hω => congrArg _ (h ω hω)

lemma avg_mono (h : ∀ ω ∈ P.atoms, X ω ≤ Y ω) : P.avg X ≤ P.avg Y :=
  sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (P.nonneg ω hω)

lemma avg_nonneg (h : ∀ ω ∈ P.atoms, 0 ≤ X ω) : 0 ≤ P.avg X :=
  sum_nonneg fun ω hω => mul_nonneg (P.nonneg ω hω) (h ω hω)

@[simp] lemma avg_const (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, P.total, one_mul]

lemma avg_le {c : ℝ} (h : ∀ ω ∈ P.atoms, X ω ≤ c) : P.avg X ≤ c :=
  (P.avg_mono (Y := fun _ => c) h).trans_eq (P.avg_const _)

lemma le_avg {c : ℝ} (h : ∀ ω ∈ P.atoms, c ≤ X ω) : c ≤ P.avg X :=
  (P.avg_const c).symm.le.trans (P.avg_mono h)

lemma avg_add (X Y : Ω → ℝ) : P.avg (fun ω => X ω + Y ω) = P.avg X + P.avg Y := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (X Y : Ω → ℝ) : P.avg (fun ω => X ω - Y ω) = P.avg X - P.avg Y := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_neg (X : Ω → ℝ) : P.avg (fun ω => -X ω) = -P.avg X := by
  simp only [avg, mul_neg, sum_neg_distrib]

lemma avg_mul_const (X : Ω → ℝ) (c : ℝ) : P.avg (fun ω => X ω * c) = P.avg X * c := by
  simp only [avg, ← mul_assoc, sum_mul]

lemma avg_const_mul (c : ℝ) (X : Ω → ℝ) : P.avg (fun ω => c * X ω) = c * P.avg X := by
  simpa only [mul_comm c] using P.avg_mul_const X c

lemma avg_div (X : Ω → ℝ) (c : ℝ) : P.avg (fun ω => X ω / c) = P.avg X / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

lemma avg_sum (s : Finset ι) (f : ι → Ω → ℝ) :
    P.avg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

lemma avg_comm (Q : FiniteLaw Γ) (f : Ω → Γ → ℝ) :
    P.avg (fun ω => Q.avg (f ω)) = Q.avg (fun z => P.avg fun ω => f ω z) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma abs_avg_le (X : Ω → ℝ) : |P.avg X| ≤ P.avg (fun ω => |X ω|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun ω hω => ?_
  rw [abs_mul, abs_of_nonneg (P.nonneg ω hω)]

lemma abs_avg_sub_le (X Y : Ω → ℝ) :
    |P.avg X - P.avg Y| ≤ P.avg (fun ω => |X ω - Y ω|) := by
  rw [← avg_sub]
  exact P.abs_avg_le _

lemma avg_convex {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (hx : ∀ ω ∈ P.atoms, X ω ∈ s) : f (P.avg X) ≤ P.avg (fun ω => f (X ω)) :=
  hf.map_sum_le P.nonneg P.total hx

lemma prob_nonneg (E : Ω → Prop) : 0 ≤ P.prob E :=
  P.avg_nonneg fun _ _ => by split <;> norm_num

lemma prob_le_one (E : Ω → Prop) : P.prob E ≤ 1 :=
  P.avg_le fun _ _ => by split <;> norm_num

lemma markov (X : Ω → ℝ) (hx : ∀ ω ∈ P.atoms, 0 ≤ X ω)
    {c : ℝ} (hc : 0 < c) : P.prob (fun ω => c ≤ X ω) ≤ P.avg X / c := by
  rw [prob, le_div_iff₀ hc, ← avg_mul_const]
  apply P.avg_mono
  intro ω hω
  split
  · simpa
  · simpa using hx ω hω

@[simp] lemma avg_centered (X : Ω → ℝ) : P.avg (P.centered X) = 0 := by
  unfold centered
  rw [avg_sub,avg_const,sub_self]

lemma var_nonneg (X : Ω → ℝ) : 0 ≤ P.var X := P.avg_nonneg fun _ _ => sq_nonneg _

lemma var_def (X : Ω → ℝ) : P.var X = P.avg (fun ω => X ω ^ 2) - (P.avg X)^2 := by
  simp only [var,centered,sub_sq,avg_add,avg_sub,avg_mul_const,avg_const_mul,avg_const]
  ring

lemma cov_def (X Y : Ω → ℝ) : P.cov X Y =
    P.avg (fun ω => X ω * Y ω) - P.avg X * P.avg Y := by
  simp only [cov,centered,mul_sub,sub_mul,avg_sub,avg_mul_const,avg_const_mul,avg_const]
  ring

lemma var_add (X Y : Ω → ℝ) :
    P.var (fun ω => X ω + Y ω) = P.var X + P.var Y + 2 * P.cov X Y := by
  simp only [var_def,cov_def,add_sq,avg_add,← mul_assoc]
  rw [show (fun ω => 2 * X ω * Y ω) = (fun ω => 2 * (X ω * Y ω)) by ext; ring,
    avg_const_mul]
  ring

lemma avg_mul_sq_le (X Y : Ω → ℝ) :
    (P.avg (fun ω => X ω * Y ω))^2 ≤
      P.avg (fun ω => (X ω)^2) * P.avg (fun ω => (Y ω)^2) := by
  have he (f g : Ω → ℝ) :
      P.avg (fun ω => f ω * g ω) =
      ∑ ω ∈ P.atoms, Real.sqrt (P.mass ω)*f ω * (Real.sqrt (P.mass ω)*g ω) := by
    apply sum_congr rfl
    intro ω hω
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (P.nonneg ω hω)]
  simp only [sq] at *
  rw [he X Y, he X X, he Y Y]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq P.atoms
    (fun ω => Real.sqrt (P.mass ω)*X ω) (fun ω => Real.sqrt (P.mass ω)*Y ω)

lemma cov_sq_le (X Y : Ω → ℝ) : (P.cov X Y)^2 ≤ P.var X * P.var Y :=
  P.avg_mul_sq_le (P.centered X) (P.centered Y)

lemma var_le_second (X : Ω → ℝ) : P.var X ≤ P.avg (fun ω => (X ω)^2) := by
  rw [P.var_def]
  exact sub_le_self _ (sq_nonneg _)

lemma sqrt_var_triangle (X Y : Ω → ℝ) :
    Real.sqrt (P.var (fun ω => X ω + Y ω)) ≤ Real.sqrt (P.var X) + Real.sqrt (P.var Y) := by
  have hc : P.cov X Y ≤ Real.sqrt (P.var X) * Real.sqrt (P.var Y) := by
    rw [← Real.sqrt_mul (P.var_nonneg _)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (P.cov_sq_le X Y))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [var_add, add_sq, Real.sq_sqrt (P.var_nonneg _), Real.sq_sqrt (P.var_nonneg _)]
  linarith

lemma dyadic_variance_error (X Y D : Ω → ℝ)
    (hi : P.avg (fun ω => X ω * Y ω) = P.avg X * P.avg Y)
    {M : ℝ} (hM : 0 ≤ M) (hd : P.avg (fun ω => (D ω)^2) ≤ M^2) :
    |P.var (fun ω => X ω + Y ω + D ω) - P.var X - P.var Y| ≤
      M^2 + 2*M*Real.sqrt (P.var X + P.var Y) := by
  have hd' := (P.var_le_second D).trans hd
  have he : P.var (fun ω => X ω + Y ω) = P.var X + P.var Y := by
    rw [var_add,cov_def,hi]
    ring
  have hc := P.cov_sq_le (fun ω => X ω + Y ω) D
  rw [he] at hc
  have hs := add_nonneg (P.var_nonneg X) (P.var_nonneg Y)
  have hu := Real.abs_le_sqrt (hc.trans (mul_le_mul_of_nonneg_left hd' hs))
  rw [Real.sqrt_mul hs, Real.sqrt_sq hM, abs_le] at hu
  rw [var_add,he,abs_le]
  constructor <;> linarith [P.var_nonneg D, hu.1, hu.2, sq_nonneg M]

end FiniteLaw
end
end FirstBatch.IV
