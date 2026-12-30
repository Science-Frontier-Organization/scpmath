import FirstBatch.IV.PPPDiscrepancyGap
import FirstBatch.IV.PPPDiscrepancyRosenthal
import FirstBatch.IV.PPPProduct

/-! # One joint law of independent slots and the total discrepancy -/

namespace FirstBatch.IV.Poisson.Discrepancy
open MeasureTheory ProbabilityTheory PPP Finset
open scoped NNReal unitInterval Classical
noncomputable section

variable {ι : Type*}

abbrev Sample (ι : Type*) := ι → Trial

def law (q : ι → I) : Measure (Sample ι) := Measure.infinitePi (fun i => trial (q i))
instance law_prob (q : ι → I) : IsProbabilityMeasure (law q) := by unfold law; infer_instance

def N (i : ι) (ω : Sample ι) := count (ω i)
def B (i : ι) (ω : Sample ι) := bit (ω i)
def Y (i : ι) (ω : Sample ι) := gap (ω i)

def total (s : Finset ι) (ω : Sample ι) := ∑ i ∈ s, Y i ω
def budget (q : ι → I) (s : Finset ι) := ∑ i ∈ s, (q i:ℝ)^2

variable (q : ι → I) {k : ℕ}

theorem slot_law (i : ι) : (law q).map (fun ω => ω i) = trial (q i) :=
  (projection (fun j => trial (q j)) i).map_eq

theorem slot_indep : iIndepFun (fun i (ω : Sample ι) => ω i) (law q) :=
  projections_indep (fun j => trial (q j))

lemma measurable_N (i : ι) : Measurable (N i) :=
  (measurable_of_countable count).comp (measurable_pi_apply i)

lemma measurable_B (i : ι) : Measurable (B i) :=
  (measurable_of_countable bit).comp (measurable_pi_apply i)

lemma measurable_Y (i : ι) : Measurable (Y i) :=
  (measurable_of_countable gap).comp (measurable_pi_apply i)

lemma measurable_total (s : Finset ι) : Measurable (total s) :=
  Finset.measurable_sum _ fun i _ => measurable_Y i

lemma Y_nonneg (i : ι) (ω : Sample ι) : 0 ≤ Y i ω := gap_nonneg _

lemma total_nonneg (s : Finset ι) (ω : Sample ι) : 0 ≤ total s ω :=
  sum_nonneg fun i _ => Y_nonneg i ω

lemma budget_nonneg (s : Finset ι) : 0 ≤ budget q s := sum_nonneg fun _ _ => sq_nonneg _

theorem N_law (i : ι) : (law q).map (N i) = poissonMeasure (rate (q i)) := by
  rw [← trial_count,← slot_law q i,Measure.map_map (measurable_of_countable count)
    (measurable_pi_apply i)]
  rfl

theorem B_true (i : ι) : (law q).real {ω | B i ω = true} = q i := by
  have h := trial_bit (q i)
  rw [← slot_law q i,Measure.real,Measure.map_apply (measurable_pi_apply i)
    (Set.to_countable _).measurableSet] at h
  exact h

theorem N_indep : iIndepFun (@N ι) (law q) :=
  (slot_indep q).comp (fun _ => count) (fun _ => measurable_of_countable _)

theorem B_indep : iIndepFun (@B ι) (law q) :=
  (slot_indep q).comp (fun _ => bit) (fun _ => measurable_of_countable _)

theorem Y_indep : iIndepFun (@Y ι) (law q) :=
  (slot_indep q).comp (fun _ => gap) (fun _ => measurable_of_countable _)

theorem pair_indep : iIndepFun (fun i (ω : Sample ι) => (N i ω, B i ω)) (law q) :=
  (slot_indep q).comp (fun _ x => (count x,bit x)) (fun _ => measurable_of_countable _)

theorem Y_moment (i : ι) (hk : 0 < k) :
    Integrable (fun ω => Y i ω ^ k) (law q) ∧
    (∫ ω, Y i ω ^ k ∂law q) ≤ gapConst k * (q i:ℝ)^2 := by
  obtain ⟨hi,he⟩ := gap_moment (q i) hk
  have m := (measurable_pi_apply (X := fun _ : ι => Trial) i).aemeasurable (μ := law q)
  have mh := (measurable_of_countable (fun x => gap x ^ k)).aestronglyMeasurable
    (μ := (law q).map (fun ω => ω i))
  refine ⟨(integrable_map_measure mh m).mp (by rwa [slot_law]),?_⟩
  unfold Y
  rw [← integral_map m mh,slot_law]
  exact he

theorem Y_mean (i : ι) :
    Integrable (Y i) (law q) ∧ (∫ ω, Y i ω ∂law q) ≤ (q i:ℝ)^2 := by
  have m := (measurable_pi_apply (X := fun _ : ι => Trial) i).aemeasurable (μ := law q)
  have mh := (measurable_of_countable gap).aestronglyMeasurable
    (μ := (law q).map (fun ω => ω i))
  refine ⟨(integrable_map_measure mh m).mp (by rw [slot_law]; exact (gap_mean _).1),?_⟩
  unfold Y
  rw [← integral_map m mh,slot_law]
  exact gap_mean_le _

theorem total_moment (s : Finset ι) (hk : 0 < k) :
    Integrable (fun ω => total s ω ^ k) (law q) ∧
    (∫ ω, total s ω ^ k ∂law q) ≤ positiveConst k *
      (budget q s ^ k + gapConst k * budget q s) := by
  obtain ⟨hi,he⟩ := positive_sum_bound s measurable_Y Y_nonneg (Y_indep q) hk
    (fun i _ => (Y_moment q i hk).1)
  refine ⟨hi,he.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (positiveConst_nonneg k))⟩
  · exact pow_le_pow_left₀ (sum_nonneg fun i _ => integral_nonneg (Y_nonneg i))
      (sum_le_sum fun i _ => (Y_mean q i).2) _
  · rw [budget,mul_sum]
    exact sum_le_sum fun i _ => (Y_moment q i hk).2

end
end FirstBatch.IV.Poisson.Discrepancy
