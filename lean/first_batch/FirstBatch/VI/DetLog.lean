import FirstBatch.VI.DetList
import FirstBatch.VI.DetPrefix

/-!
# VI, §6.5 — the logarithmic-prefix obstruction

The compiler in `Store.compile` needs a polynomial upper bound for 2^m.
The logarithmic hypothesis implies that bound, allowing finitely many
exceptions. The conclusion holds for any deterministic source language.
-/

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Order Phase6B.Boolean
open Asymptotics Filter Topology
noncomputable section

variable {K h : ℕ → ℕ} {c : ℝ} {f : Language}

theorem logb_le_digit (n : ℕ) : Real.logb 2 ((n:ℝ)+2) ≤ (digit n : ℝ) * 2 := by
  have a : (1:ℝ) ≤ digit n := by exact_mod_cast digit_pos n
  have b := Nat.lt_floor_add_one (Real.logb 2 ((n:ℝ)+2))
  rw [← digit_eq] at b
  linarith

theorem logb_nonneg (n : ℕ) : 0 ≤ Real.logb 2 ((n:ℝ)+2) :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem pow_poly_of_log (h : ∀ᶠ n in atTop, (K n:ℝ) ≤ c * Real.logb 2 ((n:ℝ)+2)) :
    Poly (fun n => 2^K n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let d := max (2*⌈c⌉₊) ((Finset.range N).sup K)
  refine ⟨d,fun n => ?_⟩
  have hd : K n ≤ digit n * d := by
    rcases Nat.lt_or_ge n N with small|big
    · have upper : K n ≤ d := le_trans
        (Finset.le_sup (f:=K) (Finset.mem_range.mpr small)) (le_max_right ..)
      exact upper.trans (Nat.le_mul_of_pos_left _ (digit_pos n))
    · have u := mul_le_mul (Nat.le_ceil c) (logb_le_digit n) (logb_nonneg n)
        (Nat.cast_nonneg _)
      have e : (K n:ℝ) ≤ (digit n:ℝ) * (2 * (⌈c⌉₊:ℝ)) :=
        (hN n big).trans (u.trans_eq (by ring))
      exact Nat.le_trans (by exact_mod_cast e : K n ≤ digit n * (2*⌈c⌉₊))
        (Nat.mul_le_mul_left _ (le_max_left ..))
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) hd)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)) d

def Logarithmic (K : ℕ → ℕ) : Prop :=
  (fun n => (K n:ℝ)) =O[atTop] (fun n => Real.logb 2 ((n:ℝ)+2))

theorem Logarithmic.bound (g : Logarithmic K) :
    ∃ c : ℝ, ∀ᶠ n in atTop, (K n:ℝ) ≤ c * Real.logb 2 ((n:ℝ)+2) := by
  obtain ⟨c,h⟩ := Asymptotics.IsBigO.bound g
  refine ⟨c,?_⟩
  filter_upwards [h] with n hn
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (K n)),
    abs_of_nonneg (logb_nonneg n)] using hn

theorem Logarithmic.poly (g : Logarithmic K) : Poly (fun n => 2^K n) :=
  pow_poly_of_log g.bound.choose_spec

theorem Logarithmic.graph (g : Logarithmic K) (M : ℕ) :
    Poly (fun n => 2^(K n/M)) :=
  g.poly.mono (fun n => Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _))

/-- A strict strengthening of the prefix observation. The *same*
deterministic program realizes the language with zero rereads and its
only accepting query trace is the increasing list of prefix positions. -/
theorem logarithmic_prefix_exact (log : LogMap K) (le : ∀ n, K n ≤ n)
    (g : Logarithmic K) (hf : L f) :
    ∃ B : Program, Single B ∧ B.guesses = 0 ∧
      ∀ {n} (x : Tape n) w, Success B x w ↔
        changed K f n x ∧ w = Store.addresses (le n) :=
  Store.compile log le g.poly hf

theorem logarithmic_prefix (log : LogMap K) (le : ∀ n, K n ≤ n)
    (g : Logarithmic K) (hf : L f) :
    L (changed K f) ∧ RO (changed K f) ∧ D (fun _ => 0) (changed K f) ∧
      OnePass (changed K f) ∧ Poly (fun n => 2^(K n/step)) := by
  obtain ⟨u,v⟩ := Store.belongs log le g.poly hf
  exact ⟨u.in_L,u.subset,u,v,g.graph step⟩

theorem logarithmic_cut (log : LogMap h)
    (bound : ∀ n, (h n:ℝ) ≤ c * Real.logb 2 ((n:ℝ)+2)) (d : ℕ) :
    let K := cutLength h d
    LogMap K ∧ (∀ n, (K n:ℝ) ≤ d*c*Real.logb 2 ((n:ℝ)+2)) ∧
      L (changed K hard) ∧ RO (changed K hard) ∧ D (fun _ => 0) (changed K hard) ∧
      OnePass (changed K hard) ∧ Poly (fun n => 2^(K n/step)) := by
  intro K
  have le : ∀ n, K n ≤ n := fun _ => min_le_left ..
  have sz (n) : (K n:ℝ) ≤ d*c*Real.logb 2 ((n:ℝ)+2) := by
    have a : (K n:ℝ) ≤ d * (h n:ℝ) := by exact_mod_cast (show K n ≤ d*h n from min_le_right ..)
    rw [mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left (bound _) (Nat.cast_nonneg _))
  have p := pow_poly_of_log (Eventually.of_forall sz)
  have ok := cut_ok log d
  obtain ⟨u,v⟩ := Store.belongs ok le p Verifier.in_L
  exact ⟨ok,sz,u.in_L,u.subset,u,v,p.mono (fun _ => Nat.pow_le_pow_right (by decide)
    (Nat.div_le_self _ _))⟩

#print axioms logarithmic_prefix_exact
#print axioms logarithmic_prefix
#print axioms logarithmic_cut
end
end FirstBatch.VI
