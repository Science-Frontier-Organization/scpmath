import FirstBatch.V.Minimax

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

/-- At each clock tick an adaptive rule can buy at most one additional
unit across the entire stream. A running case may be paused, resumed
or abandoned. Stopped strategies extend by zero increments. Dependence
on the past is expressed by invariance under matching transcripts, so
there is no regularity requirement on impossible records. -/
structure Adaptive (D : Cap) (B : ℝ) (f : Path → ℝ) where
  clock : ℕ → Path → ℕ → ℕ
  initial : ∀ w i, clock 0 w i = 0
  meas : ∀ t i, Measurable fun w => clock t w i
  mono : ∀ w i, Monotone fun t => clock t w i
  step : ∀ t w n, (∑ i ∈ range n, clock (t+1) w i) ≤ (∑ i ∈ range n, clock t w i)+1
  cap : ∀ t w i, inCap D (clock t w i)
  causal : ∀ t w v, seeds w v → clock t v = clock t w →
    (∀ i, matchAt w v i (clock t w i)) → clock (t+1) v = clock (t+1) w
  measurable : Measurable f
  result : ∀ w v, seeds w v → clock ⌊B⌋₊ v = clock ⌊B⌋₊ w →
    (∀ i, matchAt w v i (clock ⌊B⌋₊ w i)) → f v = f w

variable {D : Cap} {B : ℝ} {f : Path → ℝ}

namespace Adaptive
variable (p : Adaptive D B f)

theorem elapsed (w : Path) (t : ℕ) (s : Finset ℕ) : (∑ i ∈ s, p.clock t w i) ≤ t := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range s
  refine (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => Nat.zero_le _)).trans ?_
  induction t with
  | zero => simp [p.initial]
  | succ t ih => exact (p.step t w n).trans (Nat.succ_le_succ ih)

theorem stable_until {w v : Path} {T : ℕ} (s : seeds w v)
    (r : ∀ i, matchAt w v i (p.clock T w i)) (t : ℕ) (h : t ≤ T) :
    p.clock t v = p.clock t w := by
  induction t with
  | zero => funext i; rw [p.initial,p.initial]
  | succ t ih =>
    apply p.causal t w v s (ih (by omega))
    exact fun i => record_le _ _ (p.mono w i (show t ≤ T by omega)) (r i)

def allocation (hb : 0 ≤ B) : Allocation D B f where
  effort := p.clock ⌊B⌋₊
  meas := p.meas _
  output := p.measurable
  cap := p.cap _
  budget w s := by
    refine le_trans ?_ (Nat.floor_le hb)
    exact_mod_cast p.elapsed w ⌊B⌋₊ s
  stable w v e h :=
    let q := p.stable_until e h _ le_rfl
    ⟨q,p.result w v e q h⟩

end Adaptive

namespace Plan
variable (p : Plan D B f)

def prior (w : Path) (i : ℕ) := ∑ j ∈ range i, p.paid w j
def serial (n : ℕ) (w : Path) (i : ℕ) := min (p.paid w i) (n - p.prior w i)

theorem prior_succ (w : Path) (i : ℕ) :
    p.prior w (i+1) = p.prior w i + p.paid w i := sum_range_succ _ _

theorem prior_mono (w : Path) : Monotone (p.prior w) :=
  monotone_nat_of_le_succ fun i => by rw [prior_succ]; omega

theorem paid_meas (i : ℕ) : Measurable fun w => p.paid w i := p.allocation.meas i

theorem serial_meas (n i : ℕ) : Measurable fun w => p.serial n w i := by
  have a : Measurable (fun w => p.prior w i) := by
    unfold prior
    exact Finset.measurable_sum _ fun j _ => p.paid_meas j
  exact (p.paid_meas i).min ((measurable_of_countable (fun z => n-z)).comp a)

theorem serial_sum (n : ℕ) (w : Path) (i : ℕ) :
    (∑ j ∈ range i, p.serial n w j) = min (p.prior w i) n := by
  induction i with
  | zero => simp [prior]
  | succ i ih =>
    rw [sum_range_succ,ih,prior_succ,serial]
    omega

theorem finished (w : Path) (i : ℕ) : p.serial ⌊B⌋₊ w i = p.paid w i := by
  have e : p.prior w (i+1) ≤ ⌊B⌋₊ := by
    apply Nat.le_floor
    unfold prior paid
    rw [Nat.cast_sum]
    exact p.budget w _
  rw [prior_succ] at e
  rw [serial,min_eq_left (by omega)]

theorem complete (w : Path) {n i : ℕ} (h : p.prior w (i+1) ≤ n) :
    p.serial n w i = p.paid w i := by
  rw [prior_succ] at h
  rw [serial,min_eq_left (by omega)]

theorem reached {n i : ℕ} {w v : Path} (e : seeds w v)
    (_q : p.serial n v = p.serial n w)
    (r : ∀ j, matchAt w v j (p.serial n w j)) (h : p.prior w i ≤ n) :
    p.prior v i = p.prior w i ∧ p.offer v i = p.offer w i := by
  have a (j : ℕ) (hj : j < i) : matchAt w v j (p.offer w j) := by
    have z := r j
    rw [p.complete w ((p.prior_mono w hj).trans h)] at z
    exact record_extended z
  refine ⟨?_,p.causal _ _ _ e a⟩
  apply sum_congr rfl
  intro j hj
  have g := mem_range.mp hj
  rw [paid,paid,p.causal _ _ j e (fun k hk => a k (hk.trans g))]
  exact congrArg Prod.fst (a j g)

theorem next_bill {x y : Case} {k r : ℕ}
    (e : record x (min (billed y.1 k) r) = record y (min (billed y.1 k) r)) :
    min (billed x.1 k) (r+1) = min (billed y.1 k) (r+1) := by
  by_cases h : billed y.1 k ≤ r
  · rw [min_eq_left h] at e
    exact congrArg (fun t => min t (r+1)) (congrArg Prod.fst (record_extended e))
  · rw [min_eq_right (le_of_not_ge h)] at e
    have g := lt_of_not_ge h
    have u := g.trans_le (billed_le _ _)
    have v : r < billed x.1 k := (overrun_known x k r u).mpr (by
      rw [e]; exact (overrun_known y k r u).mp g)
    omega

theorem serial_next {w v : Path} (n : ℕ) (e : seeds w v)
    (q : p.serial n v = p.serial n w)
    (r : ∀ i, matchAt w v i (p.serial n w i)) :
    p.serial (n+1) v = p.serial (n+1) w := by
  funext i
  by_cases h : p.prior w i ≤ n
  · obtain ⟨a,b⟩ := p.reached e q r h
    rw [serial,serial,a,show n+1-p.prior w i = (n-p.prior w i)+1 by omega,paid,paid,b]
    exact next_bill (r i)
  · have g : n < p.prior v i := by
      by_contra! z
      have rr (j) : matchAt v w j (p.serial n v j) := by rw [q]; exact (r j).symm
      have a := p.reached (fun j => (e j).symm : seeds v w) q.symm rr z
      omega
    unfold serial
    omega

def execute : Adaptive D B f where
  clock := p.serial
  initial w i := by simp [serial]
  meas := p.serial_meas
  mono w i := fun t u h => min_le_min le_rfl (Nat.sub_le_sub_right h _)
  step t w n := by rw [serial_sum,serial_sum]; omega
  cap _ w i := inCap_smaller (p.allocation.cap w i) (min_le_left _ _)
  causal t _ _ e q r := p.serial_next t e q r
  measurable := p.output
  result w v e _ r := by
    simp only [p.finished] at r
    exact p.readout w v e (p.pass w v r)

end Plan

def adaptive (D : Cap) (B : ℝ) := {f | Nonempty (Adaptive D B f)}

theorem adaptive_class (F : Measure ℕ) (D : Cap) (hb : 0 ≤ B) :
    Between F D B (adaptive D B) where
  upper _ p := ⟨p.execute⟩
  lower f h := h.elim fun p => (allocation_class F D B).lower f ⟨p.allocation hb⟩

#print axioms adaptive_class

end
end FirstBatch.V
