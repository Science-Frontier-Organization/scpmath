import FirstBatch.V.AuditLaw

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

theorem end_fraction {m r : ℕ} (hm : m ≤ 33) (hr : r+1 ≤ m) :
    (endValue m r:ℝ)/scale r = 1/(offset m (r+1):ℝ) := by
  have a : 0 < offset m (r+1) := by unfold offset; omega
  have b : offset m (r+1) ≤ 35 := by unfold offset; omega
  have h := F_pos
  rw [endValue,scale,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_div_charZero (show offset m (r+1) ∣ F from Nat.dvd_factorial a b)]
  field_simp
  ring

namespace Lottery
variable (p : Lottery) (v : p.Valid)
theorem recip_row {m : ℕ} (hm : m ≤ 33) (r b : ℕ) (hr : r ≤ m) (hb : b ≤ r) :
    (∫ w, reciprocal p.X b (offset m r) w ∂iid (p.law v)) =
      (p.row m r b:ℝ)/scale r := by
  induction r generalizing b with
  | zero =>
    have z := Nat.eq_zero_of_le_zero hb
    subst b
    have e (w) : done p.X 0 w = 0 :=
      by simpa using (p.cost v).done_le w (M:=0) le_rfl
    have a : 0 < offset m 0 := by unfold offset; omega
    have b : offset m 0 ≤ 35 := by unfold offset; omega
    have d : offset m 0 ∣ F := Nat.dvd_factorial a b
    have t := F_pos
    simp only [reciprocal,e,Nat.cast_zero,add_zero,integral_const,
      show (iid (p.law v)).real Set.univ = 1 by simp,one_smul,row,scale,pow_zero,one_mul,Nat.cast_div_charZero d]
    field_simp
  | succ r ih =>
    have t := test_reciprocal (p.cost v) (Nat.cast_nonneg (α:=ℝ) b)
      (offset m (r+1)) (by unfold offset; omega)
    have u (i : Fin 3) :
        (∫ w, reciprocal p.X b (offset m (r+1)) (prepend i w) ∂iid (p.law v)) =
        (shift (endValue m r) (p.price i) (p.row m r) b:ℝ)/scale r := by
      have hi : 1 ≤ p.price i := by
        exact_mod_cast (show 1 ≤ (p.price i:ℝ) from (p.cost v).lo i)
      simp_rw [reciprocal_step (p.cost v) (Nat.cast_nonneg b)]
      by_cases g : p.price i ≤ b
      · have a : p.X i ≤ b := Nat.cast_le.mpr g
        have o : offset m (r+1)+1 = offset m r := by unfold offset; omega
        simp only [if_pos a,shift,if_pos g,o]
        rw [show (b:ℝ)-p.X i = ((b-p.price i:ℕ):ℝ) from (Nat.cast_sub g).symm]
        exact ih _ (by omega) (by omega)
      · have a : ¬p.X i ≤ b := mt Nat.cast_le.mp g
        simp only [if_neg a,shift,if_neg g,end_fraction hm hr,integral_const]
        simp
    rw [peel _ t.meas (t.int _),p.average v,u,u,u]
    rw [row,scale_succ]
    simp only [weighted,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    simp [price]
    ring

theorem recip_exact {m b : ℕ} (hm : m ≤ 33) (hb : b ≤ m) :
    (∫ w, reciprocal p.X b 2 w ∂iid (p.law v)) = (p.coeff m b:ℝ)/scale m := by
  rw [p.coeff_exact v hm hb]
  simpa only [show offset m m = 2 by unfold offset; omega] using p.recip_row v hm m b le_rfl hb

end Lottery

end Audit

end
end FirstBatch.V
