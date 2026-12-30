import FirstBatch.V.RetryModel

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

open scoped Classical

/-- Extensional transcript condition even for an oracle given all q's.
The rule can use the seeds, q, and the attempts already paid for, including
their success indicators. Keeping these fixed preserves both effort and
the output. In particular a failed prefix cannot license looking ahead. -/
structure Policy (f : History → ℝ) where
  effort : History → ℕ → ℕ
  meas : ∀ i, Measurable fun w => effort w i
  output : Measurable f
  stable : ∀ w v, (∀ i, qAt v i = qAt w i) → seeds (observe w) (observe v) →
    (∀ i, matchAt (observe w) (observe v) i (effort w i)) →
    effort v = effort w ∧ f v = f w

def liftPolicy {B : ℝ} {g : Path → ℝ} (a : Allocation none B g) :
    Policy (g ∘ observe) where
  effort w := a.effort (observe w)
  meas i := (a.meas i).comp meas_observe
  output := a.output.comp meas_observe
  stable w v _ := a.stable (observe w) (observe v)

namespace Policy

variable {f : History → ℝ} (a : Policy f) {B : ℝ}

def seen (w : History) := {i | hit (delay w i) (a.effort w i)}
theorem inspect (i : ℕ) : MeasurableSet {w | i ∈ a.seen w} :=
  (measurableSet_lt measurable_const (meas_delay i)).inter
    (measurableSet_le (meas_delay i) (a.meas i))

def Expected (μ : Measure History) (B : ℝ) :=
  ∃ T : History → ℝ, Integrable T μ ∧ (∫ w, T w ∂μ) ≤ B ∧
    ∀ᵐ w ∂μ, ∀ s : Finset ℕ, ∑ i ∈ s, (a.effort w i : ℝ) ≤ T w

theorem lift_expected {g : Path → ℝ} (p : Allocation none B g)
    (μ : Measure History) [IsProbabilityMeasure μ] :
    (liftPolicy p).Expected μ B :=
  ⟨fun _ => B,integrable_const _,by simp,Eventually.of_forall fun w => p.budget (observe w)⟩

theorem seen_bound (w : History) {s : Finset ℕ} (h : (s : Set ℕ) ⊆ a.seen w) :
    (s.card : ℝ) ≤ ∑ i ∈ s, (a.effort w i : ℝ) := by
  have e : (∑ _ ∈ s, (1:ℝ)) ≤ ∑ i ∈ s, (a.effort w i : ℝ) := by
    apply sum_le_sum
    intro i hi
    have u : hit (delay w i) (a.effort w i) := h hi
    exact_mod_cast show 1 ≤ a.effort w i from u.1.trans_le u.2
  simpa using e

theorem int_effort {μ : Measure History} (h : a.Expected μ B) (i : ℕ) :
    Integrable (fun w => (a.effort w i:ℝ)) μ := by
  obtain ⟨T,t,_,b⟩ := h
  refine t.mono' ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (a.meas i)).aestronglyMeasurable ?_
  filter_upwards [b] with w hw
  simpa using hw {i}

theorem mean_effort {μ : Measure History} (h : a.Expected μ B) (s : Finset ℕ) :
    ∑ i ∈ s, (∫ w, (a.effort w i:ℝ) ∂μ) ≤ B := by
  have e := fun i (_ : i ∈ s) => a.int_effort h i
  obtain ⟨T,t,g,b⟩ := h
  rw [←integral_finset_sum s e]
  exact (integral_mono_ae (integrable_finset_sum s e) t
    (b.mono fun _ hw => hw s)).trans g

variable (κ : Kernel I ℕ) [IsMarkovKernel κ] (ν : Measure I) [IsProbabilityMeasure ν]
  (p : Profile I)

theorem unobserved (w v : History)
    (h : ∀ i, v i = w i ∨ v i = (signs κ ν p).τ (w i))
    (e : ∀ i ∈ a.seen w, v i = w i) : a.seen v = a.seen w ∧ f v = f w := by
  have c (i) : qAt v i = qAt w i ∧ (v i).2 = (w i).2 ∧ delay v i = delay w i := by
    unfold qAt delay
    rcases h i with g|g <;> rw [g] <;> exact ⟨rfl,rfl,rfl⟩
  have u (i) : matchAt (observe w) (observe v) i (a.effort w i) := by
    change record (reveal (v i).1) _ = record (reveal (w i).1) _
    by_cases g : i ∈ a.seen w
    · rw [e i g]
    · have n : ¬hit (w i).1.2 (a.effort w i) := g
      have d : (v i).1.2 = (w i).1.2 := (c i).2.2
      simp [reveal,record,billed,d,n]
  obtain ⟨r,b⟩ := a.stable w v (fun i => (c i).1) (fun i => (c i).2.1) u
  refine ⟨?_,b⟩
  ext i
  simp only [seen,Set.mem_setOf_eq,r,(c i).2.2]

def selected : Selection (signs κ ν p) where
  seen := a.seen
  meas := a.inspect
  stable w v h e := (a.unobserved κ ν p w v h e).1

theorem reads : (a.selected κ ν p).Reads f :=
  fun w v h e => (a.unobserved κ ν p w v h e).2

theorem stops (h : a.Expected (experiment κ (p.law ν)) B) :
    (a.selected κ ν p).Stops := by
  obtain ⟨T,t,_,b⟩ := h
  refine ⟨T,t,?_⟩
  filter_upwards [b] with w hw
  constructor
  · change (a.seen w).Finite
    by_contra h
    obtain ⟨s,hs,e⟩ := Set.Infinite.exists_subset_card_eq h (⌊T w⌋₊+1)
    have q := (a.seen_bound w hs).trans (hw s)
    rw [e,Nat.cast_add,Nat.cast_one] at q
    exact (Nat.lt_floor_add_one _).not_le q
  · intro n
    let s := (range n).filter (fun i => i ∈ a.seen w)
    exact (a.seen_bound w (s:=s) (fun _ hi => (mem_filter.mp hi).2)).trans (hw s)

end Policy

end Retry

end
end FirstBatch.V
