import FirstBatch.IV.PPPDiscrepancySum

/-! # IV, Appendix A.1 — the Stirling expansion of Poisson moments

We follow the printed argument. The recurrence for Stirling numbers of
the second kind expands ordinary powers in falling factorials. A single
Poisson shift at each order computes the corresponding expectations.
There is no division by the intensity, even at order zero. -/

namespace FirstBatch.IV.Poisson.PPP
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

/-- Stirling numbers of the second kind, given by the usual recurrence
for partitions into nonempty blocks. The new element is either a singleton
or belongs to one of the existing blocks. -/
def stirlingSecond : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | a+1, j+1 => stirlingSecond a j + (j+1)*stirlingSecond a (j+1)

lemma stirlingSecond_vanish {a j : ℕ} (hj : a < j) : stirlingSecond a j = 0 := by
  induction a generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ a ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [stirlingSecond,ih (by omega : a < j),ih (by omega : a < j+1)]
      simp

lemma stirlingSecond_diag (a : ℕ) : stirlingSecond a a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [stirlingSecond,ih,stirlingSecond_vanish (Nat.lt_succ_self _)]
    simp

/-- The change of degree also holds above the diagonal j > n. -/
lemma descFactorial_step (n j : ℕ) :
    n * n.descFactorial j = n.descFactorial (j+1) + j * n.descFactorial j := by
  rw [Nat.descFactorial_succ,← add_mul]
  rcases le_or_gt j n with h|h
  · rw [Nat.sub_add_cancel h]
  · simp [Nat.descFactorial_of_lt h]

/-- First displayed expansion in Appendix A.1, including n = a = 0. -/
theorem pow_stirlingSecond (n a : ℕ) :
    n^a = ∑ j ∈ range (a+1), stirlingSecond a j * n.descFactorial j := by
  induction a with
  | zero => simp [stirlingSecond]
  | succ a ih =>
    let g (j : ℕ) := j * stirlingSecond a j * n.descFactorial j
    have hs : (∑ j ∈ range (a+1), g (j+1)) = ∑ j ∈ range (a+1), g j := by
      calc
        _ = ∑ j ∈ range (a+1+1), g j := by
          rw [sum_range_succ' g (a+1)]
          simp [g]
        _ = _ := by
          rw [sum_range_succ g (a+1)]
          simp [g,stirlingSecond_vanish (Nat.lt_succ_self a)]
    rw [pow_succ',ih,mul_sum,sum_range_succ' (fun j => stirlingSecond (a+1) j *
      n.descFactorial j) (a+1)]
    simp only [stirlingSecond,zero_mul,add_zero,add_mul (stirlingSecond a _),sum_add_distrib]
    unfold g at hs
    rw [hs,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,descFactorial_step]
    ring

lemma real_pow_stirlingSecond (n a : ℕ) :
    (n:ℝ)^a = ∑ j ∈ range (a+1), (stirlingSecond a j : ℝ) * n.descFactorial j := by
  exact_mod_cast pow_stirlingSecond n a

/-- All falling factorial moments of the Poisson measure. -/
theorem poisson_descFactorial (u : ℝ≥0) (j : ℕ) :
    Integrable (fun n : ℕ => (n.descFactorial j : ℝ)) (poissonMeasure u) ∧
    (∫ n : ℕ, (n.descFactorial j : ℝ) ∂poissonMeasure u) = (u:ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e (n : ℕ) : (n.descFactorial (j+1) : ℝ) =
        (n:ℝ) * ((n-1).descFactorial j : ℝ) := by
      cases n with
      | zero => simp [Nat.zero_descFactorial_succ]
      | succ n => rw [Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
    have h := poisson_shift u (fun n => Nat.cast_nonneg (n.descFactorial j)) ih.1
    simp only [e,pow_succ',← ih.2]
    exact h

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {u : ℝ≥0}

/-- E[(N)ⱼ] = λʲ for an actual Poisson variable on the given space. -/
theorem factorial_moment (mN : Measurable N) (hN : P.map N = poissonMeasure u) (j : ℕ) :
    Integrable (fun ω => ((N ω).descFactorial j : ℝ)) P ∧
    (∫ ω, ((N ω).descFactorial j : ℝ) ∂P) = (u:ℝ)^j := by
  have mf := (measurable_of_countable (fun n : ℕ => (n.descFactorial j : ℝ))).aestronglyMeasurable
    (μ := P.map N)
  have t := poisson_descFactorial u j
  rw [← hN] at t
  exact ⟨(integrable_map_measure mf mN.aemeasurable).mp t.1,
    (integral_map mN.aemeasurable mf).symm.trans t.2⟩

/-- The exact ordinary moment polynomial, valid also at order zero. -/
theorem poisson_stirling_moment (mN : Measurable N) (hN : P.map N = poissonMeasure u) (a : ℕ) :
    Integrable (fun ω => (N ω:ℝ)^a) P ∧
    (∫ ω, (N ω:ℝ)^a ∂P) =
      ∑ j ∈ range (a+1), (stirlingSecond a j:ℝ) * (u:ℝ)^j := by
  have hi (j : ℕ) := (factorial_moment mN hN j).1.const_mul (stirlingSecond a j : ℝ)
  simp only [real_pow_stirlingSecond]
  refine ⟨integrable_finset_sum _ (fun j _ => hi j),?_⟩
  rw [integral_finset_sum _ (fun j _ => hi j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,(factorial_moment mN hN j).2]

/-- A possible Cₐ in (A.1) is the sum of the Stirling coefficients. -/
def stirlingConst (a : ℕ) : ℝ := ∑ j ∈ range (a+1), (stirlingSecond a j:ℝ)

lemma stirlingConst_pos (a : ℕ) : 0 < stirlingConst a := by
  have h : (stirlingSecond a a:ℝ) ≤ stirlingConst a :=
    single_le_sum (f := fun j => (stirlingSecond a j:ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (mem_range.mpr (Nat.lt_succ_self a))
  rw [stirlingSecond_diag] at h
  exact lt_of_lt_of_le (by norm_num) h

lemma poisson_power_step {x : ℝ} (hx : 0 ≤ x) {a j : ℕ} (hj : 1 ≤ j) (ha : j ≤ a) :
    x^j ≤ x + x^a := by
  rcases le_total x 1 with h|h
  · refine (pow_le_pow_of_le_one hx h hj).trans ?_
    rw [pow_one]
    exact le_add_of_nonneg_right (pow_nonneg hx _)
  · exact (pow_le_pow_right₀ h ha).trans (le_add_of_nonneg_left hx)

lemma stirling_polynomial_le {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 0 < a) :
    (∑ j ∈ range (a+1), (stirlingSecond a j:ℝ) * x^j) ≤
      stirlingConst a * (x+x^a) := by
  rw [stirlingConst,sum_mul]
  refine sum_le_sum fun j hj => ?_
  cases j with
  | zero =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp [stirlingSecond]
  | succ j =>
    exact mul_le_mul_of_nonneg_left
      (poisson_power_step hx (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hj)))
      (Nat.cast_nonneg _)

/-- Equation (A.1) by the Stirling expansion, with its exact intermediate
moment formula. No earlier ordinary-moment estimate is used. -/
theorem appendixA1_stirling (mN : Measurable N) (hN : P.map N = poissonMeasure u)
    {a : ℕ} (ha : 0 < a) :
    Integrable (fun ω => (N ω:ℝ)^a) P ∧
    (∫ ω, (N ω:ℝ)^a ∂P) = (∑ j ∈ range (a+1), (stirlingSecond a j:ℝ) * (u:ℝ)^j) ∧
    (∫ ω, (N ω:ℝ)^a ∂P) ≤ stirlingConst a * ((u:ℝ)+(u:ℝ)^a) := by
  obtain ⟨hi,he⟩ := poisson_stirling_moment mN hN a
  exact ⟨hi,he,he.trans_le (stirling_polynomial_le u.coe_nonneg ha)⟩

/-- The independent-sum version, also for an empty family. -/
theorem appendixA1_stirling_sum [IsProbabilityMeasure P] {X : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (mX : ∀ i, Measurable (X i)) (hX : ∀ i, P.map (X i) = poissonMeasure (r i))
    (hind : iIndepFun X P) (s : Finset ι) {a : ℕ} (ha : 0 < a) :
    let total := ∑ i ∈ s, (r i:ℝ)
    P.map (fun ω => ∑ i ∈ s, X i ω) = poissonMeasure (∑ i ∈ s, r i) ∧
    Integrable (fun ω => (∑ i ∈ s, (X i ω:ℝ))^a) P ∧
    (∫ ω, (∑ i ∈ s, (X i ω:ℝ))^a ∂P) =
      (∑ j ∈ range (a+1), (stirlingSecond a j:ℝ) * total^j) ∧
    (∫ ω, (∑ i ∈ s, (X i ω:ℝ))^a ∂P) ≤ stirlingConst a * (total+total^a) := by
  have h := poisson_sum mX hX hind s
  refine ⟨h,?_⟩
  simpa only [Nat.cast_sum,NNReal.coe_sum] using
    appendixA1_stirling (Finset.measurable_sum _ fun i _ => mX i) h ha

#print axioms pow_stirlingSecond
#print axioms factorial_moment
#print axioms poisson_stirling_moment
#print axioms appendixA1_stirling
#print axioms appendixA1_stirling_sum

end
end FirstBatch.IV.Poisson.PPP
