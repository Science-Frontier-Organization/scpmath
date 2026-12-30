import FirstBatch.VI.Admissible

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Filter Topology

/-! The unnumbered example immediately before Theorem 6.5.
Computing the highest bit of the integer square root uses no real arithmetic. -/

namespace Dyadic

def root := lowerRoot 1 2
def scale (n : ℕ) := 2^(root n).log2

lemma root_eq (n : ℕ) : root n = power (1/2) n := by
  simp only [root,lowerRoot,power,Nat.cast_ofNat,Nat.cast_one]

lemma le_root {n k : ℕ} : k ≤ root n ↔ k^2 ≤ n := by
  cases k with
  | zero => simp
  | succ k =>
    rw [←not_lt, Nat.lt_succ_iff, root,←lower_test (by decide : 0 < 2),pow_one,not_lt]

lemma root_pos {n : ℕ} (hn : 0 < n) : 0 < root n := by
  rw [←Nat.succ_le_iff,le_root]
  simpa using hn

lemma exponent {n : ℕ} (hn : 0 < n) :
    (root n).log2 = Nat.log 2 n / 2 := by
  have eq (k : ℕ) : k ≤ (root n).log2 ↔ k ≤ Nat.log 2 n / 2 := by
    rw [Nat.le_log2 (root_pos hn).ne',le_root,←pow_mul,Nat.le_div_iff_mul_le (by decide : 0<2),
      Nat.pow_le_iff_le_log (by decide : 1<2) hn.ne']
  exact Nat.le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

theorem formula (n : ℕ) :
    scale n = if n = 0 then 1 else 2^⌊Real.logb 2 (n:ℝ)/2⌋₊ := by
  by_cases e : n = 0
  · subst n
    have r : root 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [root,←lower_test (by decide : 0 < 2)]
      decide
    simp [scale,r]
  · have eq : ⌊Real.logb 2 (n:ℝ) / (↑(2:ℕ):ℝ)⌋₊ = Nat.log 2 n / 2 := by
      rw [Nat.floor_div_natCast]
      simpa only [Nat.cast_ofNat] using congrArg (fun a : ℕ => a/2)
        (Real.natFloor_logb_natCast 2 n)
    push_cast at eq
    rw [if_neg e,scale,exponent (Nat.pos_of_ne_zero e),eq]

theorem logspace : LogMap scale :=
  (lemmaC1 1 (by decide : 0<2)).1.post (F:=fun _ v => 2^v.log2) (fun _ a => a.high)

lemma bounds {n : ℕ} (hn : 0<n) : scale n ≤ root n ∧ root n < 2 * scale n := by
  refine ⟨Nat.log2_self_le (root_pos hn).ne',?_⟩
  rw [scale,Nat.log2_eq_log_two,Nat.mul_comm,←pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem theta {n : ℕ} (hn : 0<n) :
    (scale n:ℝ) ≤ (n:ℝ)^((1:ℝ)/2) ∧ (n:ℝ)^((1:ℝ)/2) < 2 * (scale n : ℝ) := by
  obtain ⟨l,r⟩ := bounds hn
  rw [root_eq,power] at l r
  exact ⟨(Nat.cast_le.mpr l).trans (Nat.floor_le (by positivity)),
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast r)⟩

theorem grows : Grows scale := by
  have g := power_grows (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  constructor
  · intro d
    filter_upwards [g.tall (2*d),eventually_gt_atTop 0] with n hn e
    have r := (bounds e).2
    rw [root_eq] at r
    rw [mul_assoc] at hn
    omega
  · intro d
    filter_upwards [g.short d,eventually_gt_atTop 0] with n hn e
    have r := (bounds e).1
    rw [root_eq] at r
    exact (Nat.mul_le_mul_left _ r).trans hn

theorem gap {m n : ℕ} (h : scale m < scale n) : 2 * scale m ≤ scale n := by
  unfold scale at *
  have e : (root m).log2 < (root n).log2 :=
    Nat.lt_of_not_ge (fun le => (not_le.mpr h) (Nat.pow_le_pow_right (by decide) le))
  rw [mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) e

theorem no_pair {a b : ℝ} (e : 1/2 ≤ a/b) (K U) : ¬ Admissible scale a b K U := by
  intro p
  obtain ⟨n,x,y⟩ := ((eventually_lt_of_lt_liminf (e.trans_lt p.lower) (ratio_bound _ _)).and
    (eventually_lt_of_limsup_lt p.upper p.bounded)).exists
  have pos : (0:ℝ) < scale n := by unfold scale; positivity
  rw [ratio,div_lt_one pos] at y
  rw [ratio,lt_div_iff₀ pos] at x
  have r : (2:ℝ) * (scale (K n) : ℝ) ≤ scale n := by
    exact_mod_cast gap (m:=K n) (n:=n) (by exact_mod_cast y)
  linarith

#print axioms formula
#print axioms logspace
#print axioms theta
#print axioms grows
#print axioms no_pair
end Dyadic
end
end FirstBatch.VI
