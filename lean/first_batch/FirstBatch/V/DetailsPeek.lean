import FirstBatch.V.AfterSignals
import Mathlib.Probability.BorelCantelli

/-! # The counterfactual lookahead in §§8.1 and 8.4

Here all units' first-attempt indicators may be inspected *before* paying.
The selector below is not offered as an admissible rule in Theorem 8.1.
-/

namespace FirstBatch.V.Retry.After
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval ENNReal Classical
noncomputable section

/-- Index 0 of the reply tape is the first paid attempt on a fresh unit. -/
theorem first_reply (x : Draw) : answer x 0 = true ↔ x.1.2 = 1 := by
  unfold answer bits
  split_ifs <;> simp_all <;> omega

/-- The input to the selector consists only of the counterfactual first
replies, not the propensities or latent outcomes. -/
def firstReplies (w : Space) : Bits := fun i => answer (w i) 0

theorem firstReplies_meas : Measurable firstReplies :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply 0).comp
    (answer_meas.comp (measurable_pi_apply i))

private def candidate (k : ℕ) (b : Bits) (i : ℕ) : Prop :=
  (k ≤ i ∧ b i = true) ∨ (i = 0 ∧ ¬∃ j ≥ k, b j = true)

private theorem candidate_exists (k : ℕ) (b : Bits) : ∃ i, candidate k b i := by
  by_cases h : ∃ j ≥ k, b j = true
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,Or.inl hi⟩
  exact ⟨0,Or.inr ⟨rfl,h⟩⟩

/-- Pick the first immediate success at index ≥ k. Use 0 by convention
when there is no such success. -/
def peek (k : ℕ) (b : Bits) : ℕ := Nat.find (candidate_exists k b)

theorem peek_meas (k : ℕ) : Measurable (peek k) := by
  have m (j : ℕ) : MeasurableSet {b : Bits | k ≤ j ∧ b j = true} :=
    (MeasurableSet.const _).inter ((measurable_pi_apply j) (measurableSet_singleton _))
  have n : MeasurableSet {b : Bits | ∃ j ≥ k, b j = true} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion m
  exact measurable_find (candidate_exists k) fun i =>
    (m i).union ((MeasurableSet.const _).inter n.compl)

theorem peek_first (k : ℕ) (b : Bits) (h : ∃ j ≥ k, b j = true) :
    k ≤ peek k b ∧ b (peek k b) = true ∧ ∀ i, k ≤ i → i < peek k b → b i = false := by
  have e : k ≤ peek k b ∧ b (peek k b) = true :=
    (Nat.find_spec (candidate_exists k b)).resolve_right fun r => r.2 h
  refine ⟨e.1,e.2,fun i lo hi => ?_⟩
  have n : ¬ b i = true := fun p =>
    Nat.find_min (candidate_exists k b) hi (Or.inl ⟨lo,p⟩)
  simpa using n

variable (P : Measure Latent) [IsProbabilityMeasure P]

private abbrev drawLaw := (joint geoKernel P).prod randomTape

private theorem delay_mass (k : ℕ) :
    drawLaw P {x | x.1.2 = k} = geoMix (propensities P) {k} := by
  have e : {x : Draw | x.1.2 = k} = {x : Record | x.2 = k} ×ˢ (Set.univ : Set Tape) := by
    ext x
    simp
  have h : geoMix (propensities P) = marginal (induced geoKernel P) :=
    (induced_costs geoKernel P).symm
  rw [e,drawLaw,Measure.prod_prod,measure_univ,mul_one,h,marginal,induced,
    Measure.map_map measurable_fst meas_reveal,
    Measure.map_apply (measurable_fst.comp meas_reveal) (measurableSet_singleton _)]
  rfl

/-- The probability of an immediate success is positive precisely when
the propensity law puts positive mass on (0,1]. -/
theorem immediate_possible :
    0 < ((joint geoKernel P).prod randomTape) {x | answer x 0 = true} ↔
    0 < propensities P {q | 0 < (q:ℝ)} := by
  simp only [first_reply]
  rw [delay_mass,geoMix_apply]
  have p (q : I) : geo q {1} = ENNReal.ofReal q := by simpa using geo_succ q 0
  simp only [p]
  rw [lintegral_pos_iff_support (measurable_subtype_coe.ennreal_ofReal)]
  have e : Function.support (fun q : I => ENNReal.ofReal (q:ℝ)) = {q : I | 0 < (q:ℝ)} := by
    ext q
    change ENNReal.ofReal (q:ℝ) ≠ 0 ↔ 0 < (q:ℝ)
    exact pos_iff_ne_zero.symm.trans ENNReal.ofReal_pos
  rw [e]

/-- With positive success opportunity the counterfactual scan succeeds
almost surely after any starting index. In particular it can find
arbitrarily many distinct immediate successes in the actual mixed model. -/
theorem peek_success (h : 0 < propensities P {q | 0 < (q:ℝ)}) :
    (∀ k, Measurable (fun w => peek k (firstReplies w))) ∧
    ∀ᵐ w ∂law P, ∀ k, let j := peek k (firstReplies w)
      k ≤ j ∧ answer (w j) 0 = true ∧ (w j).1.2 = 1 ∧
        ∀ i, k ≤ i → i < j → answer (w i) 0 = false := by
  refine ⟨fun k => (peek_meas k).comp firstReplies_meas,?_⟩
  let A := {x : Draw | answer x 0 = true}
  let E := fun i : ℕ => (fun w : Space => w i) ⁻¹' A
  have m : MeasurableSet A :=
    ((measurable_pi_apply 0).comp answer_meas) (measurableSet_singleton true)
  have hm (i : ℕ) : MeasurableSet (E i) := measurable_pi_apply i m
  have he (i : ℕ) : law P (E i) = drawLaw P A :=
    (coord (drawLaw P) i).measure_preimage m.nullMeasurableSet
  have hi : iIndepSet E (law P) := by
    refine (iIndepSet_iff_meas_biInter hm).mpr fun s => ?_
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp (FirstBatch.V.indep (drawLaw P))
      s (sets := fun _ => A) (fun _ _ => m)
  have big : (∑' i, law P (E i)) = ∞ := by
    simp only [he]
    exact ENNReal.tsum_const_eq_top_of_ne_zero ((immediate_possible P).mpr h).ne'
  have freq : ∀ᵐ w ∂law P, w ∈ limsup E atTop := by
    refine (ae_iff_measure_eq (MeasurableSet.measurableSet_limsup hm).nullMeasurableSet).mpr ?_
    rw [measure_univ]
    exact measure_limsup_eq_one hm hi big
  filter_upwards [freq] with w hw k
  have p := peek_first k (firstReplies w)
    (frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hw) k)
  exact ⟨p.1,p.2.1,(first_reply _).mp p.2.1,p.2.2⟩

/-- If every propensity vanishes, even inspecting every potential reply
cannot produce a successful attempt. -/
theorem all_zero_no_success (h : propensities P {0} = 1) :
    ∀ᵐ w ∂law P, ∀ i j, answer (w i) j = false := by
  have e : ∀ᵐ x ∂drawLaw P, x.1.2 = 0 := by
    have m : MeasurableSet {x : Draw | x.1.2 = 0} :=
      measurable_fst.snd (measurableSet_singleton _)
    refine (ae_iff_measure_eq m.nullMeasurableSet).mpr ?_
    rw [measure_univ,delay_mass,geoMix_never,h]
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(coord (drawLaw P) i).quasiMeasurePreserving.ae e] with w hw j
  simp [answer,bits,show (w i).1.2 = 0 from hw]

/-- A concrete all-zero-propensity law, with nonzero target mean. -/
theorem no_success_example :
    let P := Measure.dirac ((0:I),(1:I))
    mean P = 1 ∧ ∀ᵐ w ∂law P, ∀ i j, answer (w i) j = false := by
  intro P
  refine ⟨by simp [mean,P],all_zero_no_success P ?_⟩
  rw [propensities,Measure.map_apply measurable_fst (measurableSet_singleton _)]
  simp [P]

#print axioms first_reply
#print axioms firstReplies_meas
#print axioms peek_meas
#print axioms peek_first
#print axioms immediate_possible
#print axioms peek_success
#print axioms all_zero_no_success
#print axioms no_success_example

end
end FirstBatch.V.Retry.After
