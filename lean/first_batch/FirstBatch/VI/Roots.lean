import FirstBatch.VI.Sublinear
import Mathlib.Analysis.MeanInequalitiesPow

/-! Appendix C. We use increasing bounded search, since only space is charged.
The tests compare natural-number powers, with no real-valued machine operation. -/
namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Filter Topology
noncomputable section

def lowerRoot (p q n : ℕ) := ⌊(n : ℝ)^((p:ℝ)/q)⌋₊
def upperRoot (p q n : ℕ) := ⌈(n : ℝ)^((p:ℝ)/q)⌉₊

variable {p q n s : ℕ}
theorem root_pow (hq : 0 < q) (p n : ℕ) :
    ((n:ℝ)^((p:ℝ)/q))^q = ↑(n^p) := by
  have h : (q:ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),div_mul_cancel₀ _ h,Real.rpow_natCast,
    Nat.cast_pow]

theorem lower_test (hq : 0 < q) :
    n^p < (s+1)^q ↔ lowerRoot p q n ≤ s := by
  rw [lowerRoot,← Nat.lt_succ_iff,Nat.floor_lt (by positivity)]
  rw [iff_comm, ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) hq.ne',root_pow hq]
  norm_cast

theorem upper_test (hq : 0 < q) :
    n^p ≤ s^q ↔ upperRoot p q n ≤ s := by
  rw [upperRoot,Nat.ceil_le]
  rw [iff_comm, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) hq.ne',root_pow hq]
  norm_cast

theorem root_cap (p : ℕ) (hq : 0 < q) (n : ℕ) :
    lowerRoot p q n ≤ upperRoot p q n ∧ upperRoot p q n ≤ (n+1)^⌈(p:ℝ)/q⌉₊ := by
  constructor
  · exact Nat.floor_le_of_le (Nat.le_ceil _)
  · rw [upperRoot,Nat.ceil_le,Nat.cast_pow,← Real.rpow_natCast]
    push_cast
    exact (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith : (n:ℝ) ≤ n+1)
      (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _))

theorem lemmaC1 (p : ℕ) (hq : 0 < q) : LogMap (lowerRoot p q) ∧ LogMap (upperRoot p q) := by
  have hu : Poly (upperRoot p q) :=
    ⟨⌈(p:ℝ)/q⌉₊,fun n => (root_cap p hq n).2.trans (Nat.pow_le_pow_left (by omega) _)⟩
  constructor
  · apply scan (hu.mono (fun n => (root_cap p hq n).1))
      (fun n s => if n^p < (s+1)^q then 0 else 1)
    · exact fun a b => ((a.pow p).lt ((b.add (Num.k 1)).pow q)).pick (Num.k 0) (Num.k 1)
    · intro n s
      simp [← lower_test hq]
  · apply scan hu (fun n s => if s^q < n^p then 1 else 0)
    · exact fun a b => ((b.pow q).lt (a.pow p)).pick (Num.k 1) (Num.k 0)
    · intro n s
      simp [← upper_test hq]

/-- Integer log by repeated halving. The quotient of s by n+3 stores the
counter and its residue stores the current dividend. Zero is the start code. -/
def dividend (n s : ℕ) := if s=0 then n+2 else s%(n+3)

theorem dividend_term : Binary dividend :=
  fun a b => (b.eq (Num.k 0)).pick (a.add (Num.k 2)) (b.mod (a.add (Num.k 3)))

def bitLoop : Loop where
  exponent := 4
  test := fun n s => dividend n s / 2
  move := fun n s => (n+3) * (s/(n+3)+1) + dividend n s / 2
  out := fun n s => s/(n+3)
  test_term := fun a b => (dividend_term a b).div (Num.k 2)
  move_term := fun a b => ((a.add (Num.k 3)).mul ((b.div (a.add (Num.k 3))).add (Num.k 1))).add
    ((dividend_term a b).div (Num.k 2))
  out_term := fun a b => b.div (a.add (Num.k 3))

theorem bit_run (n s u : ℕ) (he : dividend n s = u) (h : s/(n+3)+u ≤ n+2) :
    bitLoop.Run n s (s/(n+3) + Nat.log 2 u) := by
  induction u using Nat.strong_induction_on generalizing s with
  | h u ih =>
    have space : s < bitLoop.space n := by
      have a : s < (n+3)*(n+3) := (Nat.div_lt_iff_lt_mul (by omega : 0<n+3)).mp (by omega)
      have b : n+3 ≤ (n+2)^2 := by nlinarith
      exact a.trans_le (by
        change _ ≤ (n+2)^4
        rw [show (4:ℕ)=2*2 from rfl,pow_mul,pow_two ((n+2)^2)]
        exact Nat.mul_le_mul b b)
    by_cases hu : u < 2
    · rw [Nat.log_of_lt hu,add_zero]
      apply Loop.Run.stop space
      change dividend n s / 2 = 0
      rw [he]
      omega
    · let t := (n+3)*(s/(n+3)+1) + u/2
      have ht : t ≠ 0 := by unfold t; positivity
      have hu' : u ≤ n+2 := (Nat.le_add_left ..).trans h
      have r : u/2 < n+3 := by omega
      have quot : t/(n+3) = s/(n+3)+1 := by
        unfold t
        rw [Nat.mul_add_div (by omega : 0<n+3),Nat.div_eq_of_lt r,add_zero]
      have rem : dividend n t = u/2 := by
        rw [dividend,if_neg ht]
        unfold t
        rw [Nat.mul_add_mod,Nat.mod_eq_of_lt r]
      have next := ih (u/2) (by omega) t rem (by omega)
      have eq : bitLoop.move n s = t := by simp [bitLoop,he,t]
      apply Loop.Run.step space
      · simp [bitLoop,he]; omega
      · rw [eq,Nat.log_of_one_lt_of_le (by decide : 1<2) (by omega : 2≤u),
          show s/(n+3)+(Nat.log 2 (u/2)+1)=t/(n+3)+Nat.log 2 (u/2) by omega]
        exact next

theorem digit_log : LogMap digit := by
  refine ⟨bitLoop,fun n => ?_⟩
  simpa [digit] using bit_run n 0 (n+2) (by simp [dividend]) (by simp)

theorem inverse_roots {θ : ℝ} (pos : 0 < θ) (one : θ ≤ 1) (n : ℕ) :
    let m := ⌈(n:ℝ)^θ⁻¹⌉₊
    n ≤ m ∧ ⌊(m:ℝ)^θ⌋₊ = n := by
  intro m
  have ge : 1 ≤ θ⁻¹ := (one_le_inv₀ pos).mpr one
  have low : (n:ℝ)^θ⁻¹ ≤ m := Nat.le_ceil _
  have high : (m:ℝ) < ((n:ℝ)+1)^θ⁻¹ := by
    have u := Real.add_rpow_le_rpow_add (Nat.cast_nonneg n) zero_le_one ge
    rw [Real.one_rpow] at u
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^θ⁻¹)).trans_le u
  have ident (x : ℝ) (hx : 0 ≤ x) : (x^θ⁻¹)^θ = x := by
    rw [← Real.rpow_mul hx,inv_mul_cancel₀ pos.ne',Real.rpow_one]
  constructor
  · by_cases h : n = 0
    · omega
    · have u : (n:ℝ) ≤ m :=
        calc
          _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
            ge).trans low
      exact_mod_cast u
  · apply le_antisymm
    · rw [← Nat.lt_succ_iff,Nat.floor_lt (by positivity),Nat.cast_succ]
      exact (Real.rpow_lt_rpow (Nat.cast_nonneg m) high pos).trans_eq (ident _ (by positivity))
    · apply Nat.le_floor
      exact (ident _ (Nat.cast_nonneg n)).symm.le.trans (Real.rpow_le_rpow (by positivity) low pos.le)

#print axioms lemmaC1
#print axioms digit_log
#print axioms inverse_roots
end
end FirstBatch.VI
