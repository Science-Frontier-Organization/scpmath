import FirstBatch.V.Truncation
import FirstBatch.V.RoundMoments

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace FixedPatience
open Real
open scoped unitInterval

/-! §4.2 and §7.2. A deterministic inclusion rule is different from
the randomized patience used in (4.4). -/
def chance (H t : ℕ) := (volume : Measure I).real {_u : I | hit t H}

theorem inclusion (H t : ℕ) : chance H t = if hit t H then 1 else 0 := by
  by_cases h : hit t H
  · rw [chance,if_pos h,show {_u : I | hit t H} = Set.univ by ext; exact iff_of_true h trivial,
      measureReal_univ_eq_one]
  · rw [chance,if_neg h,show {_u : I | hit t H} = ∅ by ext; exact iff_of_false h id,
      measureReal_empty]

theorem inverse (H t : ℕ) (h : hit t H) : (chance H t)⁻¹ = 1 := by
  rw [inclusion,if_pos h,inv_one]

def weighted (H : ℕ) (x : Case) :=
  if hit x.1 H then √(x.1:ℝ) * outcome x else 0

theorem correct (P : Measure Case) [IsProbabilityMeasure P] (H : ℕ) :
    (∫ x, outcome x * (chance H x.1)⁻¹ ∂P) = lowerMean (some H) P := by
  unfold lowerMean
  congr 1
  funext x
  rw [inclusion]
  change _ = if hit x.1 H then outcome x else 0
  split_ifs <;> simp

def exampleCase : Case := (4,⟨1/2, by constructor <;> norm_num⟩)

/-- Even with no invisible mass and output already in [0,1], keeping
the randomized weight under fixed patience can double the mean. -/
theorem wrong_weight :
    let P := Measure.dirac exampleCase
    chance 4 4 = 1 ∧ target P = 1/2 ∧
    (∫ x, weighted 4 x ∂P) = 1 ∧
    (∫ x, obs 4 x ∂experiment P) = 1/2 ∧
    (∫ x, outcome x * (chance 4 x.1)⁻¹ ∂P) = 1/2 := by
  dsimp only
  rw [obs_mean,correct,inclusion]
  have s : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [target,weighted,lowerMean,integral_dirac,exampleCase,hit,visibleY,visible,outcome,s]

#print axioms correct
#print axioms wrong_weight
end FixedPatience

end
end FirstBatch.V
