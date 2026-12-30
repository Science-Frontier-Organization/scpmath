import FirstBatch.IV.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # The discrete adder and its inverse

A row with index `i` represents the `b` pointers at step `i+1`. Using
dependent finite codomains enforces the history constraint, including row zero.
The results hold pathwise, without any probabilistic assumptions.
-/

open Finset Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section

abbrev History (b : ℕ) := (i : ℕ) → Fin b → Fin (i + 1)

variable {b : ℕ} (U : History b)

/-- Equation (1.2), defined by well-founded recursion on the step number. -/
def adder : ℕ → ℕ
  | 0 => 1
  | i+1 => adder i + ∑ j : Fin b, adder (U i j).val
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self _
  · exact (U _ _).isLt

@[simp] lemma adder_zero : adder U 0 = 1 := by rw [adder]
lemma adder_succ (i : ℕ) :
    adder U (i+1) = adder U i + ∑ j : Fin b, adder U (U i j).val := by
  rw [adder]

def pointerArc (p : ℕ × Fin b) : Arc ℕ := ⟨(U p.1 p.2).val, p.1 + 1, (U _ _).isLt⟩

def slots (b m : ℕ) := (range m) ×ˢ (univ : Finset (Fin b))

@[simp] lemma mem_slots (m i : ℕ) (j : Fin b) :
    (i,j) ∈ slots b m ↔ i < m := by simp [slots]

@[simp] lemma card_slots (m : ℕ) : (slots b m).card = m * b := by simp [slots]

def row (i : ℕ) (b : ℕ) := (univ : Finset (Fin b)).image (fun j => (i,j))

@[simp] lemma mem_row (m i : ℕ) (j : Fin b) : (i,j) ∈ row m b ↔ m = i := by
  simp [row]

lemma slots_succ (b i : ℕ) : slots b (i+1) = slots b i ∪ row i b := by
  ext ⟨k,j⟩
  simp
  omega

lemma row_clique (i : ℕ) :
    ∀ p ∈ row i b, ∀ q ∈ row i b, ¬sep (pointerArc U) p q := by
  rintro ⟨m,j⟩ hm ⟨n,k⟩ hn
  obtain rfl := (mem_row _ _ _).mp hm
  obtain rfl := (mem_row _ _ _).mp hn
  exact not_or.mpr ⟨not_le_of_gt (U _ k).isLt, not_le_of_gt (U _ j).isLt⟩

lemma row_filter (i : ℕ) (j : Fin b) :
    (slots b i).filter (sep (pointerArc U) (i,j)) = slots b (U i j).val := by
  ext ⟨m,k⟩
  simp only [mem_filter, mem_slots, sep, pointerArc]
  have h₁ := (U m k).isLt
  have h₂ := (U i j).isLt
  omega

def Z (m : ℕ) := countPacks (sep (pointerArc U)) (slots b m)

lemma Z_succ (i : ℕ) : Z U (i+1) = Z U i + ∑ j : Fin b, Z U (U i j).val := by
  have hd : Disjoint (slots b i) (row i b) := by
    apply disjoint_left.mpr
    rintro ⟨m,j⟩ hm hj
    exact ((mem_slots _ _ _).mp hm).ne ((mem_row _ _ _).mp hj).symm
  unfold Z
  rw [slots_succ, countPacks_choices (sep_symm _) hd (row_clique U i), row]
  rw [sum_image (by intro a _ c _ he; exact congrArg Prod.snd he)]
  simp_rw [row_filter]

/-- Proposition 2.1. Each slot counts separately, even in the presence
of repeated choices in a row. -/
theorem interval_representation (m : ℕ) : Z U m = adder U m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [Z,slots]
    | succ i =>
      rw [Z_succ, adder_succ, ih i (Nat.lt_succ_self i)]
      exact congrArg _ (sum_congr rfl fun j _ => ih _ (U i j).isLt)

lemma adder_mono : Monotone (adder U) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [adder_succ]
  exact Nat.le_add_right _ _

lemma adder_pos (n : ℕ) : 0 < adder U n :=
  (show 0 < adder U 0 by simp).trans_le (adder_mono U (Nat.zero_le n))

lemma adder_step_lower (i : ℕ) : adder U i + b ≤ adder U (i+1) := by
  rw [adder_succ]
  refine Nat.add_le_add_left ?_ _
  calc
    b = ∑ _ : Fin b, (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum fun j _ => adder_pos U _

lemma adder_lower (n : ℕ) : 1 + b*n ≤ adder U n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (Nat.add_le_add_right ih b).trans (adder_step_lower U n)

lemma adder_step_upper (i : ℕ) : adder U (i+1) ≤ (1 + b) * adder U i := by
  rw [adder_succ, add_mul, one_mul]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Fin b, adder U i :=
      sum_le_sum fun j _ => adder_mono U (Nat.le_of_lt_succ (U i j).isLt)
    _ = _ := by simp

lemma adder_upper (n : ℕ) : adder U n ≤ (1+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (adder_step_upper U n).trans (Nat.mul_le_mul_left _ ih)

/-- Number of internal vertices in the unfolded chain, defined by
the actual recursive unfolding, independently of the leaf identity. -/
def internal : ℕ → ℕ
  | 0 => 0
  | i+1 => 1 + internal i + ∑ j : Fin b, internal (U i j).val
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self _
  · exact (U _ _).isLt

theorem leaves_internal (n : ℕ) : adder U n = 1 + b * internal U n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [internal]
    | succ i =>
      have h : ∀ j, adder U (U i j).val = 1 + b * internal U (U i j).val :=
        fun j => ih _ (U i j).isLt
      rw [adder_succ, internal, ih i (Nat.lt_succ_self i)]
      simp_rw [h]
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      ring

def L (n : ℕ) := Real.log (adder U n)

@[simp] lemma L_zero : L U 0 = 0 := by simp [L]

lemma L_mono : Monotone (L U) := by
  intro i j hij
  exact Real.log_le_log (by exact_mod_cast adder_pos U i)
    (by exact_mod_cast adder_mono U hij)

lemma L_step_upper (i : ℕ) :
    L U (i+1) ≤ L U i + Real.log (1 + b) := by
  unfold L
  have h : (0 : ℝ) < adder U i := by exact_mod_cast adder_pos U i
  rw [add_comm (Real.log _), ← Real.log_mul (by positivity) h.ne']
  exact Real.log_le_log (by exact_mod_cast adder_pos U (i+1))
    (by exact_mod_cast adder_step_upper U i)

variable (hb : 0 < b)

include hb

lemma adder_strict : StrictMono (adder U) :=
  strictMono_nat_of_lt_succ fun i => lt_of_lt_of_le
    (Nat.lt_add_of_pos_right hb) (adder_step_lower U i)

lemma L_strict : StrictMono (L U) :=
  fun i _ h => Real.log_lt_log (by exact_mod_cast adder_pos U i)
    (by exact_mod_cast adder_strict U hb h)

lemma internal_eq (n : ℕ) : internal U n = (adder U n - 1) / b := by
  rw [leaves_internal, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hb]

lemma internal_lower (n : ℕ) : n ≤ internal U n := by
  have h := adder_lower U n
  rw [leaves_internal] at h
  exact (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) hb)

/-- The deterministic error in (6.25) is bounded by 1/n. -/
lemma internal_log_error {n : ℕ} (hn : 0 < n) :
    0 ≤ L U n - Real.log b - Real.log (internal U n) ∧
    L U n - Real.log b - Real.log (internal U n) ≤ 1 / (n : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (n : ℝ) ≤ (b : ℝ) * internal U n := by
    exact_mod_cast (internal_lower U hb n).trans (Nat.le_mul_of_pos_left _ hb)
  have ht : (0 : ℝ) < internal U n := by exact_mod_cast hn.trans_le (internal_lower U hb n)
  have hbt := mul_pos hb' ht
  unfold L
  rw [sub_sub, ← Real.log_mul hb'.ne' ht.ne', leaves_internal, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, ← Real.log_div (by positivity) hbt.ne',
    add_div, div_self hbt.ne']
  refine ⟨Real.log_nonneg (by linarith [one_div_pos.mpr hbt]), ?_⟩
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [add_sub_cancel_right]
  exact one_div_le_one_div_of_le hn' hm

lemma L_tendsto : Tendsto (L U) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  exact_mod_cast ((Nat.le_mul_of_pos_left n hb).trans
    ((Nat.le_add_left (b*n) 1).trans (adder_lower U n)))

lemma crossing_exists (y : ℝ) : ∃ i, y < L U i :=
  ((L_tendsto U hb).eventually (eventually_gt_atTop y)).exists

def passage (y : ℝ) := Nat.find (crossing_exists U hb y)

lemma passage_spec (y : ℝ) : y < L U (passage U hb y) :=
  Nat.find_spec (crossing_exists U hb y)

lemma passage_le_iff {y : ℝ} {n : ℕ} : passage U hb y ≤ n ↔ y < L U n :=
  ⟨fun hn => (passage_spec U hb y).trans_le (L_mono U hn),
   fun h => Nat.find_min' (crossing_exists U hb y) h⟩

lemma lt_passage_iff {y : ℝ} {n : ℕ} : n < passage U hb y ↔ L U n ≤ y :=
  (lt_iff_not_ge _ _).trans ((passage_le_iff U hb).not.trans not_lt)

lemma passage_mono : Monotone (passage U hb) :=
  fun _ y h => (passage_le_iff U hb).mpr (h.trans_lt (passage_spec U hb y))

@[simp] lemma passage_zero : passage U hb 0 = 1 := by
  apply Nat.le_antisymm
  · rw [passage_le_iff, ← L_zero U]
    exact L_strict U hb (by decide : 0 < 1)
  · exact (lt_passage_iff U hb).mpr (by simp)

lemma passage_right_constant {y z : ℝ} (hy : y ≤ z) (hz : z < L U (passage U hb y)) :
    passage U hb z = passage U hb y :=
  le_antisymm ((passage_le_iff U hb).mpr hz) (passage_mono U hb hy)

lemma passage_right_continuous (y : ℝ) : ContinuousWithinAt (passage U hb) (Set.Ici y) y := by
  have he : passage U hb =ᶠ[𝓝[≥] y] fun _ => passage U hb y := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (passage_spec U hb y))] with z hz h
    exact passage_right_constant U hb hz h
  exact tendsto_const_nhds.congr' he.symm

/-- Lemma 7.1, with the strict passage convention of (1.8). -/
theorem overshoot {y : ℝ} (hy : 0 ≤ y) :
    0 < L U (passage U hb y) - y ∧
    L U (passage U hb y) - y ≤ Real.log (1 + b) := by
  refine ⟨sub_pos.mpr (passage_spec U hb y), ?_⟩
  have hp : 0 < passage U hb y := (lt_passage_iff U hb).mpr (by simpa using hy)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hprev := (lt_passage_iff U hb (n := i) (y := y)).mp (by omega)
  rw [hi]
  linarith [L_step_upper U i]

lemma crossing_ge_exists (y : ℝ) : ∃ i, y ≤ L U i :=
  (crossing_exists U hb y).imp fun _ h => h.le

def passageGE (y : ℝ) := Nat.find (crossing_ge_exists U hb y)

lemma passage_conventions (y : ℝ) :
    passageGE U hb y ≤ passage U hb y ∧ passage U hb y ≤ passageGE U hb y + 1 := by
  refine ⟨Nat.find_min' _ (passage_spec U hb y).le, (passage_le_iff U hb).mpr ?_⟩
  exact (Nat.find_spec (crossing_ge_exists U hb y)).trans_lt
    (L_strict U hb (Nat.lt_succ_self _))

lemma passage_tendsto : Tendsto (passage U hb) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (L U n)] with y hy
  exact ((lt_passage_iff U hb).mpr hy).le

end
end FirstBatch.IV
