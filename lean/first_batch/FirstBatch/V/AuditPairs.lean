import FirstBatch.V.AuditLaw

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

theorem peel_pair (μ : Measure α) [IsProbabilityMeasure μ] {f : (ℕ → α) → ℝ} (h : Test f) :
    (∫ w, f w ∂iid μ) =
    ∫ x, ∫ y, ∫ w, f (prepend x (prepend y w)) ∂iid μ ∂μ ∂μ := by
  rw [peel μ h.meas (h.int _)]
  congr 1
  funext x
  have q : Test (fun w => f (prepend x w)) :=
    h.comp (meas_prepend.comp (measurable_const.prodMk measurable_id))
  exact peel μ q.meas (q.int _)

theorem test_diff_div {X Z : α → ℝ} {h M : ℝ} (c : Cost X h) (hm : 0 ≤ M)
    (t : Test Z) : Test (fun w => diff Z w / done X M w) := by
  have q : Test (fun w : ℕ → α => Z (w 0) - Z (w 1)) := (t.comp (measurable_pi_apply 0)).sub (t.comp (measurable_pi_apply 1))
  have r : Test (diff Z) := by
    unfold diff
    simp only [pow_two,div_eq_mul_inv]
    exact (q.mul q).mul (Test.const _)
  have a : Test (fun n : ℕ => (n:ℝ)⁻¹) := by
    refine ⟨measurable_of_countable _,1,fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [abs_of_pos (by positivity),inv_le_one_iff₀]
      right
      exact_mod_cast Nat.succ_pos n
  simp only [div_eq_mul_inv]
  exact r.mul (a.comp (c.meas_done hm))

namespace Lottery
variable (p : Lottery) (v : p.Valid) (y : ℤ)

def residual (m : ℕ) (i j : Fin 3) := m-(p.price i + p.price j)
def cross (m : ℕ) (i j : Fin 3) :=
  (Z y i-Z y j)^2/2 * ((p.coeff m (p.residual m i j):ℝ)/scale m)

theorem two_steps (v : p.Valid) {m : ℕ} (h : 2*p.h ≤ m)
    (i j : Fin 3) (w : ℕ → Fin 3) :
    done p.X m (prepend i (prepend j w)) =
      done p.X (p.residual m i j) w + 1 + 1 := by
  have hi : p.price i ≤ p.h := Nat.cast_le (α:=ℝ) |>.mp ((p.cost v).hi _)
  have hj : p.price j ≤ p.h := Nat.cast_le (α:=ℝ) |>.mp ((p.cost v).hi _)
  have a : p.X i ≤ m := Nat.cast_le.mpr (by omega)
  have b : p.X j ≤ (m:ℝ)-p.X i :=
    le_sub_iff_add_le.mpr (by
      rw [X,X,←Nat.cast_add]
      exact Nat.cast_le.mpr (by omega))
  rw [done_prepend (p.cost v) _ _ (Nat.cast_nonneg _),if_pos a,
    done_prepend (p.cost v) _ _ (sub_nonneg.mpr a),if_pos b]
  rw [residual,Nat.cast_sub (by omega),Nat.cast_add,sub_add_eq_sub_sub]
  rfl

theorem cross_symm (m : ℕ) (i j : Fin 3) : p.cross y m i j = p.cross y m j i := by
  rw [cross,cross,show p.residual m i j = p.residual m j i by rw [residual,residual,add_comm],
    sub_sq_comm]

@[simp] theorem cross_diag (m : ℕ) (i : Fin 3) : p.cross y m i i = 0 := by
  simp [cross]
end Lottery

end Audit

end
end FirstBatch.V
