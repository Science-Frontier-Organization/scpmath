import FirstBatch.III.Deletion
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Independent observations and the parity experiment -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {X Y : Type} [Fintype X] [Fintype Y] {m d : ℕ}

namespace Law

/-- A finite vector of independent, possibly inhomogeneous observations. -/
def independent (p : Fin m → Law X) : Law (Fin m → X) :=
  ofFun (fun x => ∏ i, p i (x i)) (fun _ => prod_nonneg fun i _ => (p i).nonneg _) (by
    rw [← Fintype.prod_sum (fun i x => p i x)]
    simp)

def iid (p : Law X) (m : ℕ) : Law (Fin m → X) := independent (fun _ => p)

theorem iid_apply (p : Law X) (m : ℕ) (x : Fin m → X) :
    p.iid m x = ∏ i, p (x i) := rfl

theorem iid_map (p : Law X) (m : ℕ) (f : X → Y) :
    (p.iid m).map (fun x i => f (x i)) = (p.map f).iid m := by
  classical
  ext y
  have he := Fintype.prod_sum (fun i : Fin m => fun x : X => if f x = y i then p x else 0)
  simp only [map_apply, iid_apply]
  rw [he]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_ite_zero]
  simp only [funext_iff]
  split_ifs <;> rfl

theorem iid_product (p : Law X) (m : ℕ) (f : X → ℝ) :
    (p.iid m).mean (fun x => ∏ i, f (x i)) = (p.mean f) ^ m := by
  simp only [mean, iid_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin m => fun x => p x * f x)]
  simp

theorem iid_zero (p : Law X) (f : (Fin 0 → X) → ℝ) :
    (p.iid 0).mean f = f Fin.elim0 := by
  have h : f = fun _ => f Fin.elim0 := funext (fun x => congrArg _ (Subsingleton.elim x _))
  rw [h, mean_const]

theorem iid_succ (p : Law X) (f : (Fin (m+1) → X) → ℝ) :
    (p.iid (m+1)).mean f = p.mean fun b =>
      (p.iid m).mean fun x => f (Fin.cons b x) := by
  rw [mean, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => X)), Fintype.sum_prod_type]
  unfold mean
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change p.iid (m+1) (Fin.cons b x) * f (Fin.cons b x) = _
  rw [iid_apply, Fin.prod_univ_succ]
  simp [iid_apply, mul_assoc]

end Law

def bern (t : Prob) : Law Bit := (Law.point 0).mix (Law.point 1) t

@[simp] theorem bern_zero (t : Prob) : bern t 0 = 1 - t.val := by
  simp [bern, Law.mix_apply, Law.point_apply]

@[simp] theorem bern_one (t : Prob) : bern t 1 = t.val := by
  simp [bern, Law.mix_apply, Law.point_apply]

theorem mean_bern (t : Prob) (f : Bit → ℝ) :
    (bern t).mean f = (1-t.val) * f 0 + t.val * f 1 := by
  simp [bern, Law.mean_mix]

theorem parity_bern (q : Law (Word d)) : q.map parity = bern (θ q) := by
  ext b
  have ht := (q.map parity).total
  rw [bit_sum] at ht
  rcases bit_cases b with rfl | rfl
  · rw [bern_zero]
    change q.map parity 0 = 1 - q.map parity 1
    linarith
  · rw [bern_one]
    rfl

def sampleParity (x : Fin m → Word d) : Word m := fun i => parity (x i)

theorem parity_observations (q : Law (Word d)) (m : ℕ) :
    (q.iid m).map sampleParity = (bern (θ q)).iid m := by
  rw [← parity_bern, ← Law.iid_map]
  rfl

def family (d : ℕ) (t : Prob) := (parityLaw d 0).mix (parityLaw d 1) t

/-- Conditional simulation is independent of the unknown Bernoulli parameter. -/
def simulate (d : ℕ) (w : Word m) : Law (Fin m → Word d) :=
  Law.independent (fun i => parityLaw d (w i))

theorem simulation_cell (d : ℕ) (t : Prob) (x : Fin m → Word d) :
    (family d t).iid m x = ∑ w, (bern t).iid m w * simulate d w x := by
  have he (i : Fin m) : family d t (x i) = ∑ b, bern t b * parityLaw d b (x i) := by
    rw [bit_sum, bern_zero, bern_one]
    rfl
  rw [Law.iid_apply]
  simp only [he]
  rw [Fintype.prod_sum (fun i b => bern t b * parityLaw d b (x i))]
  exact sum_congr rfl fun w _ => prod_mul_distrib

theorem simulation (d : ℕ) (t : Prob) (g : (Fin m → Word d) → ℝ) :
    ((family d t).iid m).mean g =
      ((bern t).iid m).mean (fun w => (simulate d w).mean g) := by
  unfold Law.mean
  simp only [simulation_cell, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem simulation_parity (hd : 1 ≤ d) (w : Word m) :
    (simulate d w).map sampleParity = Law.point w := by
  apply Law.ext_mean
  intro f
  rw [Law.mean_map, Law.mean_point, ← (simulate d w).mean_const (f w)]
  apply Law.mean_congr
  intro x hx
  have he : sampleParity x = w := by
    funext i
    by_contra hn
    change parity (x i) ≠ w i at hn
    change 0 < ∏ j, parityLaw d (w j) (x j) at hx
    have hz : parityLaw d (w i) (x i) = 0 := by rw [parityLaw_apply hd, if_neg hn]
    rw [prod_eq_zero (mem_univ i) hz] at hx
    exact lt_irrefl _ hx
  rw [he]

end FirstBatch.III
