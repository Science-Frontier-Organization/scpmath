import FirstBatch.V.AuditScenarios
import FirstBatch.V.AuditReciprocal
import FirstBatch.V.AuditPairs

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

namespace Lottery
variable (p : Lottery) (v : p.Valid) (y : ℤ) {m : ℕ}

theorem cross_integral (hm : m ≤ 33) (hh : 2*p.h ≤ m) (i j : Fin 3) :
    (∫ w, diff (Z y) (prepend i (prepend j w)) /
        done p.X m (prepend i (prepend j w)) ∂iid (p.law v)) =
    p.cross y m i j := by
  have e (w : ℕ → Fin 3) : diff (Z y) (prepend i (prepend j w)) /
        done p.X m (prepend i (prepend j w)) =
        (Z y i - Z y j)^2/2 * reciprocal p.X (p.residual m i j) 2 w := by
    rw [p.two_steps v hh,reciprocal]
    change (Z y i - Z y j)^2/2 / _ = _
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul,p.recip_exact v hm (show p.residual m i j ≤ m from Nat.sub_le ..)]
  rfl

theorem cross_average (m : ℕ) :
    (∫ i, ∫ j, p.cross y m i j ∂p.law v ∂p.law v) =
    (p.numerator y m:ℝ)/(64*scale m) := by
  rw [p.average v,p.average v,p.average v,p.average v]
  simp only [cross_diag,p.cross_symm y m 1 0,p.cross_symm y m 2 0,p.cross_symm y m 2 1]
  simp only [cross,numerator,pair01,pair02,pair12,residual,
    show Z y 0 = 0 from rfl,show Z y 1 = y from rfl,show Z y 2 = 3 from rfl,
    show p.price 0 = 1 from rfl,show p.price 1 = p.h from rfl,show p.price 2 = p.mid from rfl,
    Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,cast_square,Nat.cast_ofNat,Int.cast_sub,Int.cast_ofNat]
  ring

/-- An exact fraction for the variance of the actual stopped mean.
All cost/reading dependence in each draw is retained. -/
theorem variance_exact (hm : m ≤ 33) (hh : 2*p.h ≤ m) :
    variance (stopped p.X (Z y) m) (iid (p.law v)) = (p.numerator y m:ℝ)/(64*scale m) := by
  have d := test_diff_div (p.cost v) (Nat.cast_nonneg (α:=ℝ) m) (bound_fin (Z y))
  rw [stopped_var _ (p.cost v) (Nat.cast_nonneg _) (by exact_mod_cast hh)
    (bound_fin _).meas (p.lpZ v y),peel_pair _ d]
  simp_rw [p.cross_integral v y hm hh]
  exact p.cross_average v y m

theorem ratio_exact (hm : m ≤ 33) (hh : 2*p.h ≤ m) :
    (m:ℝ)*variance (stopped p.X (Z y) m) (iid (p.law v)) /
      (variance (Z y) (p.law v) * (∫ x, p.X x ∂p.law v)) =
      ((⟨p,y,m⟩ : Scenario).num:ℝ) / (⟨p,y,m⟩ : Scenario).den := by
  rw [p.variance_exact v y hm hh,p.variance_reading v,p.mean_price v]
  simp only [Scenario.num,Scenario.den,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,
    mul_inv_rev]
  ring

#print axioms variance_exact
#print axioms ratio_exact
end Lottery

end Audit

end
end FirstBatch.V
