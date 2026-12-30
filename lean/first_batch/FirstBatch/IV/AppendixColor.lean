import FirstBatch.IV.AppendixColorTypes
import FirstBatch.IV.AppendixColorJensen
import FirstBatch.IV.CLTCollision

/-! # Appendix C.3. Equations (C.8)–(C.10) for the actual point process

The same mark is used at both endpoints of each item. In each rectangle
the natural indices below its count provide individual labels. Keeping
only these indices is sufficient for every endpoint statistic here.
-/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset ClockGrid
open Collision (Cell J)
open scoped ENNReal NNReal Classical
noncomputable section

variable {b n : ℕ} {R p : ℝ} {Ω : Type*} {A : ℕ → Ω → Cloud}

def cellMass (A : ℕ → Ω → Cloud) (b : ℕ) (R : ℝ) (t : Bool) (i : Cell n)
    (w : Ω × Marks (Edge n)) :=
  ∑ s, (endpoints A b R s t i w:ℝ)

def mixed (A : ℕ → Ω → Cloud) (b : ℕ) (R : ℝ) (s t : Bool) (i : Cell n)
    (w : Ω × Marks (Edge n)) :=
  (endpoints A b R s true i w:ℝ) * (endpoints A b R t false i w:ℝ)

def Jrb (A : ℕ → Ω → Cloud) (b n : ℕ) (R : ℝ) (w : Ω × Marks (Edge n)) :=
  ∑ i : Cell n, cellMass A b R true i w * cellMass A b R false i w

lemma Jrb_expand (A : ℕ → Ω → Cloud) (b n : ℕ) (R : ℝ) (w : Ω × Marks (Edge n)) :
    Jrb A b n R w = ∑ s, ∑ t, ∑ i : Cell n, mixed A b R s t i w := by
  unfold Jrb cellMass mixed
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma cellMass_count (b : ℕ) (R : ℝ) (t : Bool) (i : Cell n)
    (ω : Ω) (x : Marks (Edge n)) :
    cellMass A b R t i (ω,x) = ∑ a ∈ fan b R (A (horizon b n) ω) i, bit t a x := by
  rw [cellMass,Fintype.sum_bool,fan_filter,sum_filter]
  unfold endpoints paint tally
  rw [Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hne : a.1.val.1 ≠ a.1.val.2 := a.1.property.ne
  by_cases ht : x a = t
  · by_cases hl : a.1.val.1 = i
    · have hr : a.1.val.2 ≠ i := fun he => hne (hl.trans he.symm)
      simp [bin,endCell,uses,bit,ht,hl,Ne.symm hr]
    · simp [bin,endCell,uses,bit,ht,hl,Ne.symm hl,eq_comm (a := i)]
  · simp [bin,endCell,uses,bit,ht,Ne.symm ht]

lemma Jrb_eq (A : ℕ → Ω → Cloud) (b n : ℕ) (R : ℝ) (ω : Ω) (x : Marks (Edge n)) :
    Jrb A b n R (ω,x) = cross (fun i : Cell n => fan b R (A (horizon b n) ω) i) x := by
  simp only [Jrb,cross,redBlue,cellMass_count]

lemma J_eq (b n : ℕ) (R : ℝ) (C : Cloud) :
    (J b n R C:ℝ) = pairs (fun i : Cell n => fan b R C i) := by
  simp only [pairs,fan_card,J,Nat.cast_sum]

lemma Jrb_mean (A : ℕ → Ω → Cloud) (b n : ℕ) (R : ℝ) (ω : Ω) :
    (∫ x, Jrb A b n R (ω,x) ∂marks (Edge n)) = (J b n R (A (horizon b n) ω):ℝ)/2 := by
  simp_rw [Jrb_eq,J_eq]
  exact (mean _).2

variable [MeasurableSpace Ω] {P : Measure Ω}

lemma Jrb_measurable (h : Process P A volume) (b n : ℕ) (R : ℝ) :
    Measurable (Jrb A b n R) := by
  have hm (t : Bool) (i : Cell n) : Measurable (cellMass A b R t i) :=
    Finset.measurable_sum _ fun s _ =>
      (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (endpoints_measurable h ..)
  exact Finset.measurable_sum _ fun i _ => (hm true i).mul (hm false i)

theorem equationC9 (h : Process P A volume) (b n : ℕ) (R : ℝ) (hp : 1 ≤ p) :
    eLpNorm (fun ω => (J b n R (A (horizon b n) ω):ℝ)) (ENNReal.ofReal p) P ≤
      2 * eLpNorm (Jrb A b n R) (ENNReal.ofReal p) (P.prod (marks (Edge n))) := by
  simp_rw [J_eq]
  exact norm_le _ (Jrb_measurable h b n R) (Jrb_eq A b n R) hp

#print axioms equationC8
#print axioms type_independent
#print axioms Jrb_expand
#print axioms Jrb_mean
#print axioms equationC9
#print axioms equationC10

end
end FirstBatch.IV.Poisson.ItemColor
