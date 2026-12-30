import Mathlib.Tactic.FinCases
import FirstBatch.V.AuditTable
import FirstBatch.V.AuditRenewal
import Mathlib.Probability.ProbabilityMassFunction.Integrals

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

namespace Lottery
open scoped ENNReal
variable (p : Lottery)

def tickets : Fin 3 → ℕ := ![p.a,p.b,p.c]
def price : Fin 3 → ℕ := ![1,p.h,p.mid]
def X (i : Fin 3) : ℝ := p.price i
def Z (y : ℤ) : Fin 3 → ℝ := ![0,y,3]

theorem cost (v : p.Valid) : Cost p.X p.h := by
  have a := v.1
  have b := p.mid_range v
  refine ⟨measurable_of_countable _,?_,?_⟩ <;> intro i <;>
    fin_cases i <;> simp [X,price] <;> exact_mod_cast (by omega)

theorem bound_fin (f : Fin 3 → ℝ) : Test f := by
  obtain ⟨C,h⟩ := Finite.bddAbove_range (fun i => |f i|)
  exact ⟨measurable_of_countable _,C,fun i => h ⟨i,rfl⟩⟩

variable (v : p.Valid)

def lottery (v : p.Valid) : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ENNReal.ofReal ((p.tickets i:ℝ)/8)) (by
    rw [Fin.sum_univ_three,←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    have h : (p.tickets 0:ℝ) + p.tickets 1 + p.tickets 2 = 8 := by
      exact_mod_cast (show p.tickets 0+p.tickets 1+p.tickets 2 = 8 from p.total v)
    rw [←add_div,←add_div,h]
    norm_num)

abbrev law (v : p.Valid) := (p.lottery v).toMeasure

theorem average (f : Fin 3 → ℝ) :
    (∫ x, f x ∂p.law v) = (f 0*p.a + f 1*p.b + f 2*p.c)/8 := by
  rw [law,PMF.integral_eq_sum,Fin.sum_univ_three]
  simp only [lottery,PMF.ofFintype_apply,ENNReal.toReal_ofReal (by positivity :
    0 ≤ (p.tickets _:ℝ)/8),smul_eq_mul]
  change (p.a:ℝ)/8 * f 0 + (p.b:ℝ)/8 * f 1 + (p.c:ℝ)/8 * f 2 = _
  ring

theorem lpZ (y : ℤ) : MemLp (Z y) 2 (p.law v) := by
  obtain ⟨C,h⟩ := (bound_fin (Z y)).bound
  exact MemLp.of_bound (bound_fin _).meas.aestronglyMeasurable C <|
    Eventually.of_forall fun i => by rw [Real.norm_eq_abs]; exact h i

def meanNumerator (y : ℤ) : ℝ := (y:ℝ)*p.b + 3*p.c
def costNumerator := p.a + p.h*p.b + p.mid*p.c
def pair01 (y : ℤ) := p.a*p.b*y.natAbs^2
def pair02 := p.a*p.c*9
def pair12 (y : ℤ) := p.b*p.c*(y-3).natAbs^2
def varianceNumerator (y : ℤ) := p.pair01 y + p.pair02 + p.pair12 y

theorem mean_price : (∫ i, p.X i ∂p.law v) = (p.costNumerator:ℝ)/8 := by
  rw [p.average v]
  simp [X,price,costNumerator]

theorem mean_reading (y : ℤ) : (∫ i, Z y i ∂p.law v) = p.meanNumerator y/8 := by
  rw [p.average v]
  simp [Z,meanNumerator]

theorem cast_square (y : ℤ) : (y.natAbs:ℝ)^2 = (y:ℝ)^2 := by
  rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs]

theorem variance_reading (y : ℤ) : variance (Z y) (p.law v) = (p.varianceNumerator y:ℝ)/64 := by
  rw [var_eq _ (p.lpZ v y),p.mean_reading v,p.average v]
  have e : (p.a:ℝ)+p.b+p.c = 8 := by exact_mod_cast p.total v
  simp only [varianceNumerator,pair01,pair02,pair12,meanNumerator,Nat.cast_add,
    Nat.cast_mul,Nat.cast_pow,cast_square,Int.cast_sub,Int.cast_ofNat,Nat.cast_ofNat]
  change ((0:ℝ)^2 * p.a + (y:ℝ)^2*p.b + 3^2*p.c)/8 - _ = _
  rw [show (p.a:ℝ)=8-p.b-p.c by linarith]
  ring
end Lottery

end Audit

end
end FirstBatch.V
