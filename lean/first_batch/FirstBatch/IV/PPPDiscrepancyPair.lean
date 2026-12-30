import FirstBatch.IV.PPPDiscrepancySum
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.UnitInterval

/-! # IV §5.3, (5.9)–(5.11): one Poisson–Bernoulli pair

The second coordinate is an auxiliary independent coin, consulted
only when the Poisson count vanishes. -/

namespace FirstBatch.IV.Poisson.Discrepancy
open MeasureTheory ProbabilityTheory Real PPP
open scoped ENNReal NNReal unitInterval
noncomputable section

abbrev Trial := ℕ × Bool

def rate (q : I) : ℝ≥0 := ⟨q,q.2.1⟩
def rare (q : I) : ℝ := (q:ℝ) - 1 + exp (-(q:ℝ))
def rho (q : I) : ℝ := rare q / exp (-(q:ℝ))

lemma rare_nonneg (q : I) : 0 ≤ rare q := by
  unfold rare
  linarith [add_one_le_exp (-(q:ℝ))]

lemma rho_range (q : I) : 0 ≤ rho q ∧ rho q ≤ 1 := by
  refine ⟨div_nonneg (rare_nonneg q) (exp_pos _).le, (div_le_one (exp_pos _)).mpr ?_⟩
  unfold rare
  linarith [q.2.2]

lemma rho_zero : rho 0 = 0 := by simp [rho,rare]
lemma rho_one : rho 1 = 1 := by simp [rho,rare,(exp_pos _).ne']

def coin (q : I) : Measure Bool :=
  (PMF.bernoulli (ENNReal.ofReal (rho q)) (ENNReal.ofReal_le_one.mpr (rho_range q).2)).toMeasure

instance coin_prob (q : I) : IsProbabilityMeasure (coin q) := by unfold coin; infer_instance

def trial (q : I) : Measure Trial := (poissonMeasure (rate q)).prod (coin q)

instance trial_prob (q : I) : IsProbabilityMeasure (trial q) := by unfold trial; infer_instance

def count (x : Trial) := x.1
def bit (x : Trial) : Bool := if count x = 0 then x.2 else true
def gap (x : Trial) : ℝ := |(count x:ℝ) - if bit x then 1 else 0|
def rareSet : Set Trial := {x | count x = 0 ∧ bit x = true}

lemma gap_nonneg (x : Trial) : 0 ≤ gap x := abs_nonneg _
lemma bit_of_pos {x : Trial} (hx : 0 < count x) : bit x = true := if_neg hx.ne'

lemma bit_of_zero {x : Trial} (hx : count x = 0) : bit x = x.2 := if_pos hx

lemma gap_of_pos {x : Trial} (hx : 0 < count x) : gap x = (count x:ℝ) - 1 := by
  have he : (1:ℝ) ≤ count x := by exact_mod_cast hx
  simp [gap,bit_of_pos hx,abs_of_nonneg (sub_nonneg.mpr he)]

lemma gap_of_zero {x : Trial} (hx : count x = 0) : gap x = if x.2 then 1 else 0 := by
  cases h : x.2 <;> simp [gap,hx,bit_of_zero hx,h]

lemma trial_count (q : I) : (trial q).map count = poissonMeasure (rate q) := Measure.fst_prod

lemma poisson_empty (q : I) : (poissonMeasure (rate q)).real {0} = exp (-(q:ℝ)) := by
  rw [Measure.real,poisson_zero,ENNReal.toReal_ofReal (exp_pos _).le]
  rfl

lemma trial_empty (q : I) : (trial q).real {x | count x = 0} = exp (-(q:ℝ)) := by
  have h := congrArg (fun m => Measure.real m {0}) (trial_count q)
  simpa only [Measure.real,Measure.map_apply (measurable_of_countable count)
    (measurableSet_singleton _)] using h.trans (poisson_empty q)

lemma trial_nonempty (q : I) :
    (trial q).real {x | count x ≠ 0} = 1 - exp (-(q:ℝ)) := by
  change (trial q).real {x | count x = 0}ᶜ = _
  rw [measureReal_compl (Set.to_countable _).measurableSet,trial_empty]
  simp [Measure.real]

lemma coin_true (q : I) : (coin q).real {true} = rho q := by
  rw [coin,Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.bernoulli_apply,Bool.cond_true,ENNReal.toReal_ofReal (rho_range q).1]

lemma trial_rare (q : I) : (trial q).real rareSet = rare q := by
  have he : rareSet = ({0} : Set ℕ) ×ˢ ({true} : Set Bool) := by
    ext x
    rcases x with ⟨n,b⟩
    by_cases h : n = 0 <;> simp [rareSet,bit,count,h]
  rw [he,trial,measureReal_prod_prod,poisson_empty,coin_true,rho,
    mul_div_cancel₀ _ (exp_pos _).ne']

/-- The conditional rule (5.10), including both endpoints. -/
theorem conditional (q : I) :
    (trial q).real rareSet / (trial q).real {x | count x = 0} = rho q := by
  rw [trial_rare,trial_empty,rho]

/-- Equation (5.11). -/
theorem trial_bit (q : I) : (trial q).real {x | bit x = true} = q := by
  have he : {x | bit x = true} = {x | count x ≠ 0} ∪ rareSet := by
    ext x
    by_cases h : count x = 0 <;> simp [rareSet,bit,h]
  have hd : Disjoint {x | count x ≠ 0} rareSet :=
    Set.disjoint_left.mpr fun _ hx hy => hx hy.1
  rw [he,measureReal_union hd (Set.to_countable _).measurableSet,trial_nonempty,
    trial_rare,rare]
  ring

lemma trial_false (q : I) : (trial q).real {x | bit x = false} = 1 - (q:ℝ) := by
  have he : {x | bit x = false} = {x | bit x = true}ᶜ := by ext x; simp
  rw [he,measureReal_compl (Set.to_countable _).measurableSet,trial_bit]
  simp [Measure.real]

lemma endpoints :
    (∀ᵐ x ∂trial 0, count x = 0 ∧ bit x = false) ∧ (∀ᵐ x ∂trial 1, bit x = true) := by
  have h₁ : ∀ᵐ x ∂trial 0, count x = 0 := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    simpa using trial_nonempty 0
  have h₂ : ∀ᵐ x ∂trial 0, bit x = false := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    simpa using trial_bit 0
  refine ⟨h₁.and h₂,?_⟩
  rw [ae_iff,← measureReal_eq_zero_iff]
  simpa using trial_false 1

end
end FirstBatch.IV.Poisson.Discrepancy
