import FirstBatch.V.AuditPacking
import Mathlib.Tactic.IntervalCases

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

/-- Tickets for the three possible costs 1, h and ⌊(h+1)/2⌋.
Weights are integer multiples of 1/8. A zero third weight gives
the two-branch examples from the independent enumeration. -/
structure Lottery where
  h : ℕ
  a : ℕ
  b : ℕ

def F : ℕ := Nat.factorial 35
def offset (m r : ℕ) := m+2-r
def scale (r : ℕ) := 8^r*F
def endValue (m r : ℕ) := 8^r * (F/offset m (r+1))

theorem F_pos : 0 < F := Nat.factorial_pos _
theorem scale_pos (n : ℕ) : 0 < scale n := Nat.mul_pos (by positivity) F_pos
theorem scale_succ (n : ℕ) : scale (n+1) = scale n * 8 := by
  simp only [scale,pow_succ]; ring
theorem scale_lt {r : ℕ} (h : r ≤ 33) : scale r < base := by
  refine lt_of_le_of_lt ?_ (show scale 33 < base by decide +kernel)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

namespace Lottery
variable (p : Lottery)
def mid := (p.h+1)/2
def c := 8-p.a-p.b
def Valid := 1 ≤ p.h ∧ p.a+p.b ≤ 8
theorem total (v : p.Valid) : p.a + p.b + p.c = 8 := by
  unfold c
  have := v.2
  omega

theorem mid_range (v : p.Valid) : 1 ≤ p.mid ∧ p.mid ≤ p.h := by
  have := v.1
  unfold mid
  omega

def weighted (x y z : ℕ) := x*p.a + y*p.b + z*p.c

/-- Numerator for the expected reciprocal count after r remaining
possible draws, with denominator 8^r·35!. The parameter b denotes the
remaining budget. Only b ≤ r and r ≤ m are used. -/
def row (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => F/offset m 0
  | r+1, b =>
    let f := row m r
    let z := endValue m r
    p.weighted (shift z 1 f b) (shift z p.h f b) (shift z p.mid f b)

/-- Same recurrence, on entire rows at once. Factoring out the old row
lets the kernel verify the range calculation with a linear-size reduction. -/
def tab (m : ℕ) : ℕ → ℕ
  | 0 => F/offset m 0
  | r+1 => tab m r * p.weighted (base^1) (base^p.h) (base^p.mid) +
      endValue m r * p.weighted (rep 1) (rep p.h) (rep p.mid)

def coeff (m b : ℕ) := digit (p.tab m m) b

theorem tab_next (m r : ℕ) :
    p.tab m (r+1) = p.weighted (pad (endValue m r) 1 (p.tab m r))
      (pad (endValue m r) p.h (p.tab m r)) (pad (endValue m r) p.mid (p.tab m r)) := by
  rw [tab]
  unfold weighted pad
  ring

theorem tab_ok (v : p.Valid) (m r : ℕ) :
    Copies (p.tab m r) (p.row m r) (r+1) := by
  induction r with
  | zero =>
    intro i hi
    interval_cases i
    · simp [Nat.ModEq,Nat.mod_one]
    · simp [tab,pack,row,Nat.ModEq]
  | succ r ih =>
    rw [tab_next]
    exact (((ih.next (endValue m r) (c:=1) (by decide)).mul p.a).add
      ((ih.next (endValue m r) v.1).mul p.b)).add
        ((ih.next (endValue m r) (p.mid_range v).1).mul p.c)

theorem row_le (v : p.Valid) (m r b : ℕ) : p.row m r b ≤ scale r := by
  induction r generalizing b with
  | zero => simpa [row,scale] using (Nat.div_le_self F (offset m 0))
  | succ r ih =>
    have d (k : ℕ) : shift (endValue m r) k (p.row m r) b ≤ scale r := by
      rw [shift]
      split_ifs
      · exact ih _
      · exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    have e := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right p.a (d 1))
      (Nat.mul_le_mul_right p.b (d p.h))) (Nat.mul_le_mul_right p.c (d p.mid))
    rw [←Nat.mul_add,←Nat.mul_add,p.total v,←scale_succ] at e
    exact e

theorem coeff_exact (v : p.Valid) {m b : ℕ} (hm : m ≤ 33) (hb : b ≤ m) :
    p.coeff m b = p.row m m b :=
  (p.tab_ok v m m).digit_eq (fun j => lt_of_le_of_lt (p.row_le v m m j) (scale_lt hm)) (Nat.lt_succ_of_le hb)

end Lottery

end Audit

end
end FirstBatch.V
