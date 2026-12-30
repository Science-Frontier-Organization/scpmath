import FirstBatch.V.AfterSignals

/-! # What knowing a unit's success parameter tells us in §8.4 -/

namespace FirstBatch.V.Retry.After
open MeasureTheory Finset
open scoped unitInterval ENNReal
noncomputable section

/-- On the original Bernoulli tape, a fixed propensity specifies the
probability of every fresh trial. The endpoints need separate treatment. -/
theorem attempt_probabilities (q : I) (j : ℕ) :
    randomTape.real {w | rawBits q w j = true} = q ∧
    randomTape.real {w | rawBits q w j = false} = 1 - (q:ℝ) := by
  have p := (trial_coins q).2 j
  have m : MeasurableSet {w | rawBits q w j = true} :=
    ((measurable_pi_apply j).comp (raw_meas q)) (measurableSet_singleton true)
  have e : {w | rawBits q w j = false} = {w | rawBits q w j = true}ᶜ := by
    ext w
    simp
  exact ⟨p,by rw [e,measureReal_compl m,measureReal_univ_eq_one,p]⟩

theorem attempt_endpoints (w : Tape) (j : ℕ) :
    rawBits 0 w j = false ∧ rawBits 1 w j = true := by
  have z : w j ∉ success 0 := fun h => (lt_irrefl (0:ℝ)) h.1
  have o : w j ∈ success 1 := ⟨zero_lt_one,(w j).2.2⟩
  simp [rawBits,coinAt,z,o]

/-- Agreement with the observed first j trials. No future bit is fixed. -/
def trialPrefix (q : I) (j : ℕ) (b : Bits) : Set Tape :=
  {w | ∀ i < j, rawBits q w i = b i}

private theorem prefix_product (q : I) (j : ℕ) (b : Bits) :
    randomTape (trialPrefix q j b) =
      ∏ i ∈ range j, randomTape {w | rawBits q w i = b i} := by
  have e : trialPrefix q j b = ⋂ i ∈ range j,
      (fun w : Tape => rawBits q w i) ⁻¹' {b i} := by
    ext w
    simp [trialPrefix]
  rw [e]
  exact ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp (trial_coins q).1
    (range j) (sets := fun i => {b i}) (fun _ _ => measurableSet_singleton _)

/-- The probability of a given reply after any specified finite bit
history, in joint-probability form, including null histories. -/
theorem attempt_after_prefix (q : I) (j : ℕ) (b : Bits) (v : Bool) :
    randomTape.real (trialPrefix q j b ∩ {w | rawBits q w j = v}) =
      randomTape.real (trialPrefix q j b) * (if v then (q:ℝ) else 1 - (q:ℝ)) := by
  let t := Function.update b j v
  have eq : trialPrefix q j b ∩ {w | rawBits q w j = v} = trialPrefix q (j+1) t := by
    ext w
    constructor
    · rintro ⟨h,g⟩ i hi
      by_cases z : i = j
      · subst i
        simpa [t] using (show rawBits q w j = v from g)
      · simpa [t,z] using h i (by omega)
    · intro h
      refine ⟨fun i hi => ?_,?_⟩
      · simpa [t,hi.ne] using h i (by omega)
      · simpa [t] using h j (Nat.lt_succ_self j)
  have p : (∏ i ∈ range j, randomTape {w | rawBits q w i = t i}) =
      randomTape (trialPrefix q j b) := by
    rw [prefix_product]
    exact prod_congr rfl fun i hi => by simp [t,(mem_range.mp hi).ne]
  rw [eq,Measure.real,prefix_product,prod_range_succ,p,ENNReal.toReal_mul]
  have e : t j = v := Function.update_self ..
  rw [e]
  exact congrArg (randomTape.real (trialPrefix q j b) * ·) (by
    cases v
    · exact (attempt_probabilities q j).2
    · exact (attempt_probabilities q j).1)

/-- For 0 < q < 1 both possible next replies have strictly positive
probability after every finite history of the attempts on this unit. -/
theorem attempt_uncertain {q : I} (h₀ : 0 < (q:ℝ)) (h₁ : (q:ℝ) < 1)
    (j : ℕ) (b : Bits) (v : Bool) :
    0 < randomTape.real (trialPrefix q j b ∩ {w | rawBits q w j = v}) ∧
    randomTape.real (trialPrefix q j b ∩ {w | rawBits q w j = v}) <
      randomTape.real (trialPrefix q j b) := by
  have p : 0 < randomTape.real (trialPrefix q j b) := by
    rw [Measure.real,prefix_product,ENNReal.toReal_prod]
    refine prod_pos fun i _ => ?_
    cases b i
    · exact (sub_pos.mpr h₁).trans_eq (attempt_probabilities q i).2.symm
    · exact h₀.trans_eq (attempt_probabilities q i).1.symm
  rw [attempt_after_prefix]
  have r : 0 < (if v then (q:ℝ) else 1 - (q:ℝ)) ∧
      (if v then (q:ℝ) else 1 - (q:ℝ)) < 1 := by
    split <;> constructor <;> linarith
  exact ⟨mul_pos p r.1,mul_lt_of_lt_one_right p r.2⟩

#print axioms attempt_probabilities
#print axioms attempt_endpoints
#print axioms attempt_after_prefix
#print axioms attempt_uncertain

end
end FirstBatch.V.Retry.After
