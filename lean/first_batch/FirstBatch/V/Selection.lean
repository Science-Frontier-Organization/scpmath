import FirstBatch.V.Tilt

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped Classical
variable {μ : Measure α} {d : Tilt μ}

/-- A sufficient condition for information accounting. Conditional on
all common data, changing unrevealed outcomes cannot change which ones
were revealed. The index set may be infinite on nonterminating paths. -/
structure Selection (d : Tilt μ) where
  seen : (ℕ → α) → Set ℕ
  meas : ∀ i, MeasurableSet {w | i ∈ seen w}
  stable : ∀ w v, (∀ i, v i = w i ∨ v i = d.τ (w i)) →
    (∀ i ∈ seen w, v i = w i) → seen v = seen w

namespace Selection
variable (s : Selection d) {f : (ℕ → α) → ℝ}

def Reads (f : (ℕ → α) → ℝ) := ∀ w v, (∀ i, v i = w i ∨ v i = d.τ (w i)) →
  (∀ i ∈ s.seen w, v i = w i) → f v = f w

def cell (t : Finset ℕ) := {w | s.seen w = (t : Set ℕ)}
def covered (n : ℕ) := {w | s.seen w ⊆ (range n: Set ℕ)}
def sum (L : α → ℝ) (n : ℕ) (w : ℕ → α) :=
  ∑ i ∈ range n, {w | i ∈ s.seen w}.indicator (fun w => L (w i)) w
def count (n : ℕ) (w : ℕ → α) := ((range n).filter (fun i => i ∈ s.seen w)).card

theorem meas_cell (t : Finset ℕ) : MeasurableSet (s.cell t) := by
  have e : s.cell t = ⋂ i : ℕ, {w | i ∈ s.seen w ↔ i ∈ t} := by
    ext w
    simp only [cell,Set.mem_setOf_eq,Set.mem_iInter,Set.ext_iff,mem_coe]
  rw [e]
  apply MeasurableSet.iInter
  intro i
  by_cases g : i ∈ t
  · simpa [g] using s.meas i
  · simpa [g,Set.compl_setOf] using (s.meas i).compl

theorem meas_covered (n : ℕ) : MeasurableSet (s.covered n) := by
  have e : s.covered n = ⋂ i : ℕ, {w | i ∈ s.seen w → i ∈ range n} := by
    ext w
    simp only [covered, Set.mem_setOf_eq,Set.mem_iInter, Set.subset_def,mem_coe]
  rw [e]
  apply MeasurableSet.iInter
  intro i
  by_cases g : i ∈ range n
  · simp [g]
  · simpa [g,Set.compl_setOf] using (s.meas i).compl

theorem invariance (i : ℕ) (w : ℕ → α) : i ∈ s.seen (d.one i w) ↔ i ∈ s.seen w := by
  have a (v : ℕ → α) (h : i ∉ s.seen v) : i ∉ s.seen (d.one i v) := by
    rw [s.stable v _ ?_ ?_]
    · exact h
    · intro j
      by_cases g : j=i
      · subst j; exact Or.inr (Function.update_self ..)
      · exact Or.inl (Function.update_of_ne g _ _)
    · intro j hj
      exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
  constructor
  · exact not_imp_not.mp (a w)
  · exact not_imp_not.mp (fun h => by simpa only [Tilt.one_sq] using a (d.one i w) h)

theorem test_sum {L : α → ℝ} (t : Test L) (n : ℕ) : Test (s.sum L n) :=
  Test.sum (range n) (fun i => (t.comp (measurable_pi_apply i)).on_set (s.meas i))

theorem sum_eq (L : α → ℝ) (n : ℕ) (w : ℕ → α) :
    s.sum L n w = ∑ i ∈ (range n).filter (fun i => i ∈ s.seen w), L (w i) := by
  simp only [sum,Finset.sum_filter,Set.indicator,Set.mem_setOf_eq]

theorem sum_bound {L : α → ℝ} {C : ℝ} (g : ∀ x, |L x| ≤ C) (n : ℕ) (w : ℕ → α) :
    |s.sum L n w| ≤ (s.count n w:ℝ) * C := by
  rw [s.sum_eq]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => g (w i))).trans_eq
    (by simp [count]))

theorem on_cell {t : Finset ℕ} {n : ℕ} (ht : t ⊆ range n) {w : ℕ → α}
    (hw : w ∈ s.cell t) (L : α → ℝ) :
    s.sum L n w = ∑ i ∈ t, L (w i) := by
  have e : (range n).filter (fun i => i ∈ s.seen w) = t := by
    ext i
    rw [mem_filter,show s.seen w = ↑t from hw,mem_coe]
    exact and_iff_right_of_imp (fun g => ht g)
  rw [s.sum_eq,e]

theorem agree (t : Finset ℕ) (w : ℕ → α) (rf : s.Reads f) :
    (s.cell t).indicator f (d.many t w) = (s.cell t).indicator f (d.all w) := by
  have h (i : ℕ) : d.all w i = d.many t w i ∨ d.all w i = d.τ (d.many t w i) := by
    by_cases g : i ∈ t <;> simp [Tilt.all,stream,Tilt.many,g]
  have h' (i : ℕ) : d.many t w i = d.all w i ∨ d.many t w i = d.τ (d.all w i) := by
    by_cases g : i ∈ t <;> simp [Tilt.all,stream,Tilt.many,g,d.involutive _]
  have eq (i) (hi : i ∈ t) : d.all w i = d.many t w i := by simp [Tilt.all,stream,Tilt.many,hi]
  by_cases g : d.many t w ∈ s.cell t
  · have a : ∀ i ∈ s.seen (d.many t w), d.all w i = d.many t w i := by
      rw [show s.seen (d.many t w) = ↑t from g]; exact eq
    have q : d.all w ∈ s.cell t := (s.stable _ _ h a).trans g
    rw [Set.indicator_of_mem g,Set.indicator_of_mem q,rf _ _ h a]
  · have q : d.all w ∉ s.cell t := by
      intro b
      have e : s.seen (d.all w) = ↑t := b
      apply g
      exact (s.stable _ _ h' (by rw [e]; exact fun i hi => (eq i hi).symm)).trans e
    rw [Set.indicator_of_not_mem g,Set.indicator_of_not_mem q]

end Selection

end
end FirstBatch.V
