import FirstBatch.VI.Linear
import FirstBatch.VI.Suffix

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean Phase6B.Ports Filter Topology
noncomputable section

def digit (n : ℕ) := Nat.log 2 (n+2)
theorem digit_pos (n) : 0 < digit n := Nat.log_pos (by decide) (by omega)

/-- Integer, epsilon-free formulations of ω(log n) and o(n).
The tests range over *all* constant integer factors. -/
structure Grows (h : ℕ → ℕ) : Prop where
  tall : ∀ d : ℕ, ∀ᶠ n in atTop, d * digit n ≤ h n
  short : ∀ d : ℕ, ∀ᶠ n in atTop, d * h n ≤ n

variable {h K U : ℕ → ℕ} {a b : ℝ} {D : ℕ}

def cutLength (h : ℕ → ℕ) (D n : ℕ) := min n (D * h n)

theorem cut_ok (hlog : LogMap h) (D) : LogMap (cutLength h D) :=
  hlog.post (F:=fun n m => min n (D*m)) (fun x y => x.min ((Num.k D).mul y))

theorem cut_poly (n d : ℕ) :
    (n+2)^d + n ≤ 2^((2*(d+2)) * digit n) := by
  have x := digit_pos n
  have y : n+2 ≤ 2^(2*digit n) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) (n+2)).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold digit at *; omega))
  calc
    _ ≤ (n+2)^(d+1) + (n+2)^(d+1) := Nat.add_le_add
      (Nat.pow_le_pow_right (by omega) (by omega))
      (by have h := Nat.pow_le_pow_right (show 0<n+2 by omega)
            (show 1 ≤ d+1 by omega)
          rw [pow_one] at h
          omega)
    _ ≤ (n+2)^(d+2) := by
      rw [pow_succ _ (d+1), ← mul_two]
      gcongr
      omega
    _ ≤ (2^(2*digit n))^(d+2) := Nat.pow_le_pow_left y _
    _ = _ := by rw [← pow_mul]; congr 1; ring

theorem linear_charge (hD : a * (den : ℝ) < D) (n : ℕ) :
    rate h a n ≤ quota (D * h n) := by
  have pos : 0 < (den:ℝ) := by exact_mod_cast den_pos
  have le : a * (h n:ℝ) ≤ (↑(D*h n):ℝ) / den := by
    rw [le_div_iff₀ pos,Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α:=ℝ) (h n))]
  have v := Nat.floor_mono le
  rwa [Nat.floor_div_natCast,Nat.floor_natCast] at v

theorem cut_obstruction (ha : 0 ≤ a) (hD : a * (den : ℝ) < D) (g : Grows h) :
    ¬ SmallWitness (changed (cutLength h D) hard) (rate h a) := by
  have dd : 0 < D := by
    have t := (mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) den)).trans_lt hD
    exact_mod_cast t
  apply prefix_lower
  intro d
  obtain ⟨n,short,big,tall⟩ :=
    ((g.short D).and ((g.tall den).and (g.tall ((2*(d+2))*step)))).exists
  have hh : h n ≤ D * h n := Nat.le_mul_of_pos_left _ dd
  have hs := Nat.le_mul_of_pos_right den (digit_pos n)
  have huge : den ≤ D * h n := hs.trans (big.trans hh)
  have exp : (2*(d+2))*digit n ≤ D*h n/step := by
    apply (Nat.le_div_iff_mul_le step_pos).mpr
    rw [mul_right_comm]
    exact tall.trans hh
  refine ⟨n,?_⟩
  rw [cutLength,min_eq_right short]
  refine ⟨short,huge,linear_charge hD n,?_⟩
  exact (Nat.add_le_add_left ((Nat.div_le_self _ _).trans short) _).trans
    ((cut_poly n d).trans (Nat.pow_le_pow_right (by decide) exp))

theorem cut_lower (ha : 0 ≤ a) (hD : a * (den : ℝ) < D) (g : Grows h) :
    ¬R h a (changed (cutLength h D) hard) := by
  rintro ⟨P,w,eq⟩
  have h' := P.family.compile _ w
  change P.family.language = _ at eq
  rw [eq] at h'
  exact cut_obstruction ha hD g h'

theorem cut_upper (hlog : LogMap h) (D : ℕ) :
    L (changed (cutLength h D) hard) ∧ AC (changed (cutLength h D) hard) ∧
    R h D (changed (cutLength h D) hard) := by
  have c := cut_ok hlog D
  refine ⟨log_L c Verifier.in_L,ac_prefix c (fun _ => min_le_left ..) (of_uniform I.hard_ac),?_⟩
  apply limited_mono _ _ _ _ (log_budget c (full _ (subset_L Verifier.in_L)))
  intro n
  change cutLength h D n ≤ rate h D n
  rw [rate,← Nat.cast_mul,Nat.floor_natCast]
  exact min_le_right ..

theorem theorem65 (hlog : LogMap h) (g : Grows h)
    (ha : 0 ≤ a) (ab : a < b) (p : Pair h a b K U) : Strict h a b := by
  obtain ⟨D,hD⟩ := exists_nat_gt (a * (den : ℝ))
  obtain ⟨l,c,u⟩ := cut_upper hlog D
  exact from_hardness ha ab p l c (to_star u) (cut_lower ha hD g)

#print axioms cut_obstruction
#print axioms theorem65
end
end FirstBatch.VI
