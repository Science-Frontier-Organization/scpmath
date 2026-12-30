import FirstBatch.IV.AppendixColorMarks
import FirstBatch.IV.CLTCollisionCount
import Mathlib.Analysis.Convex.Integral

/-! # Appendix C.3. Conditional expectation and Jensen at fixed items -/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical
noncomputable section

variable {ι κ : Type*}

def bit (s : Bool) (a : Label ι) (x : Marks ι) : ℝ := if x a = s then 1 else 0

lemma bit_measurable (s : Bool) (a : Label ι) : Measurable (bit s a) :=
  (measurable_of_countable (fun t => if t = s then (1:ℝ) else 0)).comp (measurable_pi_apply a)

lemma bit_nonneg (s : Bool) (a : Label ι) (x : Marks ι) : 0 ≤ bit s a x := by
  unfold bit
  split <;> simp

lemma bit_le (s : Bool) (a : Label ι) (x : Marks ι) : bit s a x ≤ 1 := by
  unfold bit
  split <;> simp

lemma bit_mean (s : Bool) (a : Label ι) :
    Integrable (bit s a) (marks ι) ∧ (∫ x, bit s a x ∂marks ι) = 1/2 := by
  let E : Set (Marks ι) := {x | x a = s}
  have h : MeasurableSet E := measurable_pi_apply _ (measurableSet_singleton _)
  have he : bit s a = E.indicator 1 := by ext; simp [bit,E,Set.indicator]
  rw [he,integral_indicator_one h]
  refine ⟨(integrable_const _).indicator h,?_⟩
  have hp := PPP.projection (fun _ => coin) a
  change (marks ι).real ((fun x : Marks ι => x a) ⁻¹' {s}) = _
  rw [Measure.real,marks,← Measure.map_apply hp.measurable (measurableSet_singleton _),hp.map_eq]
  exact coin_mass s

lemma bit_pair (a b : Label ι) :
    Integrable (fun x => bit true a x * bit false b x) (marks ι) ∧
    (∫ x, bit true a x * bit false b x ∂marks ι) = if b = a then 0 else 1/4 := by
  by_cases he : b = a
  · subst b
    have h (x : Marks ι) : bit true a x * bit false a x = 0 := by
      cases e : x a <;> simp [bit,e]
    simp [h]
  have hi : IndepFun (bit true a) (bit false b) (marks ι) :=
    ((PPP.projections_indep (fun _ => coin)).indepFun (Ne.symm he)).comp
      (measurable_of_countable (fun t => if t = true then (1:ℝ) else 0))
      (measurable_of_countable (fun t => if t = false then (1:ℝ) else 0))
  have ha := bit_mean true a
  have hb := bit_mean false b
  refine ⟨hi.integrable_mul ha.1 hb.1,?_⟩
  refine (hi.integral_mul_of_integrable ha.1 hb.1).trans ?_
  rw [ha.2,hb.2,if_neg he]
  norm_num

def redBlue (S : Finset (Label ι)) (x : Marks ι) : ℝ :=
  (∑ a ∈ S, bit true a x) * (∑ b ∈ S, bit false b x)

lemma rb_nonneg (S : Finset (Label ι)) (x : Marks ι) : 0 ≤ redBlue S x :=
  mul_nonneg (sum_nonneg fun _ _ => bit_nonneg ..) (sum_nonneg fun _ _ => bit_nonneg ..)

lemma rb_le (S : Finset (Label ι)) (x : Marks ι) : redBlue S x ≤ (S.card:ℝ)^2 := by
  have h (s : Bool) : (∑ a ∈ S, bit s a x) ≤ (S.card:ℝ) := by
    simpa using sum_le_sum (s := S) (fun a _ => bit_le s a x)
  rw [sq]
  exact mul_le_mul (h _) (h _) (sum_nonneg fun _ _ => bit_nonneg ..) (by positivity)

lemma rb_mean (S : Finset (Label ι)) :
    Integrable (redBlue S) (marks ι) ∧
    (∫ x, redBlue S x ∂marks ι) = (S.card.choose 2 : ℝ)/2 := by
  have e (x : Marks ι) : redBlue S x =
      ∑ a ∈ S, ∑ b ∈ S, bit true a x * bit false b x := by
    rw [redBlue,sum_mul]; simp only [mul_sum]
  have h (a : Label ι) : Integrable (fun x => ∑ b ∈ S, bit true a x * bit false b x)
      (marks ι) := integrable_finset_sum _ fun b _ => (bit_pair a b).1
  rw [show redBlue S = _ from funext e]
  refine ⟨integrable_finset_sum _ fun a _ => h a,?_⟩
  rw [integral_finset_sum _ fun a _ => h a]
  have h' (a) (ha : a ∈ S) :
      (∫ x, ∑ b ∈ S, bit true a x * bit false b x ∂marks ι) = (S.card-1:ℝ)/4 := by
    rw [integral_finset_sum _ fun b _ => (bit_pair a b).1]
    have eq (b : Label ι) :
        (∫ x, bit true a x * bit false b x ∂marks ι) =
          1/4 - (if b = a then 1/4 else 0) := by
      rw [(bit_pair a b).2]
      split <;> ring
    simp_rw [eq]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',if_pos ha]
    ring
  rw [sum_congr rfl h',sum_const,nsmul_eq_mul]
  have h₂ := Collision.twice_eq S.card
  unfold Collision.twice at h₂
  linarith

end
end FirstBatch.IV.Poisson.ItemColor
