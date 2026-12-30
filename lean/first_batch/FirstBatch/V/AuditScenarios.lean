import FirstBatch.V.AuditLaw

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Audit

namespace Lottery
variable (p : Lottery)
def numerator (y : ℤ) (m : ℕ) :=
  p.pair01 y * p.coeff m (m-(1+p.h)) +
  p.pair02 * p.coeff m (m-(1+p.mid)) +
  p.pair12 y * p.coeff m (m-(p.h+p.mid))
end Lottery

/-- Each entry specifies a joint law and one budget. -/
structure Scenario where
  p : Lottery
  y : ℤ
  m : ℕ

def samples : List Scenario :=
  [(1,7),(2,11),(3,15),(4,20),(8,33)].flatMap fun (h,M) =>
    [1,2,3,4,5].flatMap fun k => [(-2 : ℤ),1,4].flatMap fun y =>
    [2*h,3*h+1,M].map fun m => ⟨⟨h,k,6-k⟩,y,m⟩

def compared := samples.filter fun s => decide (3*s.p.h < s.m)

def correlated : List Scenario :=
  [2,3,4,5].flatMap fun h =>
    [1,2,3].map fun j => ⟨⟨h,4,4⟩,1,3*h+j⟩

def smallest : Scenario := ⟨⟨8,1,5⟩,4,25⟩
def largest : Scenario := ⟨⟨8,5,1⟩,-2,25⟩
def pairExample : Scenario := ⟨⟨2,4,4⟩,1,7⟩

namespace Scenario
variable (s : Scenario)
def num := s.m * 8 * s.p.numerator s.y s.m
def den := s.p.varianceNumerator s.y * s.p.costNumerator * scale s.m
abbrev enough := 1 ≤ s.p.h ∧ s.p.a+s.p.b ≤ 8 ∧ 2*s.p.h ≤ s.m ∧ s.m ≤ 33
abbrev fits :=
  0 < s.den ∧
    21155366961025619395822165 * s.den ≤ 22416794110717338669023232 * s.num ∧
    281811125963303686124863488 * s.num ≤ 342394789893776129945663135 * s.den
end Scenario

set_option maxRecDepth 16000 in
theorem sample_counts :
    samples.length = 225 ∧ compared.length = 150 ∧ correlated.length = 12 ∧
    (samples ++ correlated).all (fun s => decide s.enough) = true ∧
    correlated.all (fun s => decide (3*s.p.h < s.m ∧ s.p.a = 4 ∧ s.p.b = 4 ∧ s.y = 1)) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem ratio_check : compared.all (fun s => decide s.fits) = true := by
  decide +kernel

theorem extreme_ratios :
    22416794110717338669023232 * smallest.num = 21155366961025619395822165 * smallest.den ∧
    281811125963303686124863488 * largest.num = 342394789893776129945663135 * largest.den ∧
    1920 * pairExample.p.numerator pairExample.y pairExample.m = 107*(64*scale 7) := by
  decide +kernel

#print axioms ratio_check
#print axioms extreme_ratios

end Audit

end
end FirstBatch.V
