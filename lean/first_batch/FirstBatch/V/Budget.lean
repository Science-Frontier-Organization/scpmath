import FirstBatch.V.IID

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

/-- Bounds are properties of the observable cost, not of the reward.
For a.s. bounds take the source space to be the support set of those bounds. -/
structure Cost (X : α → ℝ) (h : ℝ) : Prop where
  meas : Measurable X
  lo : ∀ x, 1 ≤ X x
  hi : ∀ x, X x ≤ h

variable {X : α → ℝ} {h M : ℝ}
def spent (X : α → ℝ) (n : ℕ) (w : ℕ → α) := ∑ i ∈ range n, X (w i)
def done (X : α → ℝ) (M : ℝ) (w : ℕ → α) := sInf {n : ℕ | M < spent X (n+1) w}
def avg (Z : α → ℝ) (n : ℕ) (w : ℕ → α) := spent Z n w / n
def stopped (X Z : α → ℝ) (M : ℝ) (w : ℕ → α) := avg Z (done X M w) w

omit [MeasurableSpace α] in
@[simp] theorem spent_zero (X : α → ℝ) (w : ℕ → α) : spent X 0 w = 0 := by simp [spent]
omit [MeasurableSpace α] in
theorem spent_succ (X : α → ℝ) (n : ℕ) (w : ℕ → α) :
    spent X (n+1) w = spent X n w + X (w n) := sum_range_succ _ n

@[fun_prop] theorem meas_spent (mx : Measurable X) (n : ℕ) : Measurable (spent X n) := by
  unfold spent
  fun_prop

theorem meas_avg (mx : Measurable X) (n : ℕ) : Measurable (avg X n) :=
  (meas_spent mx n).div_const _

namespace Cost
variable (c : Cost X h) (w : ℕ → α)
include c

theorem nonneg (x : α) : 0 ≤ X x := zero_le_one.trans (c.lo x)

theorem bounds (n : ℕ) : n ≤ spent X n w ∧ spent X n w ≤ n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spent_succ,Nat.cast_succ,add_mul,one_mul]
    exact ⟨add_le_add ih.1 (c.lo _),add_le_add ih.2 (c.hi _)⟩

theorem mono : Monotone (fun n => spent X n w) :=
  monotone_nat_of_le_succ fun n => by
    simp only [spent_succ,le_add_iff_nonneg_right]
    exact c.nonneg _

theorem over (M : ℝ) : M < spent X (done X M w + 1) w := by
  have e : {n : ℕ | M < spent X (n+1) w}.Nonempty :=
    ⟨⌊M⌋₊, (Nat.lt_floor_add_one M).trans_le
      (by simpa using (c.bounds w (⌊M⌋₊+1)).1)⟩
  exact Nat.sInf_mem e

omit c [MeasurableSpace α] in
theorem fits (hm : 0 ≤ M) : spent X (done X M w) w ≤ M := by
  cases he : done X M w with
  | zero => simpa
  | succ n =>
    by_contra! no
    have g : done X M w ≤ n := Nat.sInf_le (s:={n : ℕ | M < spent X (n+1) w}) no
    omega

theorem done_le (hm : 0 ≤ M) : done X M w ≤ ⌊M⌋₊ :=
  Nat.le_floor ((c.bounds _ _).1.trans (fits (X:=X) w hm))

theorem left (M : ℝ) : M - h < spent X (done X M w) w := by
  have g := c.over w M
  rw [spent_succ] at g
  linarith [c.hi (w (done X M w))]

theorem done_ge (hm : 0 ≤ M) (n : ℕ) : n ≤ done X M w ↔ spent X n w ≤ M := by
  refine ⟨fun g => (c.mono w g).trans (fits (X:=X) w hm), fun g => ?_⟩
  by_contra! no
  exact (c.over w M).not_le ((c.mono w no).trans g)

theorem done_eq (hm : 0 ≤ M) (n : ℕ) :
    done X M w = n ↔ spent X n w ≤ M ∧ M < spent X (n+1) w := by
  rw [← c.done_ge w hm, ← not_le, ← c.done_ge w hm]
  omega

theorem done_three (hm : 0 ≤ M) (hh : 3*h ≤ M) : 3 ≤ done X M w := by
  apply (c.done_ge w hm _).mpr
  exact (c.bounds w 3).2.trans (by simpa)

theorem event (hm : 0 ≤ M) (n : ℕ) : MeasurableSet {w | done X M w = n} := by
  simp only [c.done_eq _ hm]
  exact (measurableSet_le (meas_spent c.meas n) measurable_const).inter
    (measurableSet_lt measurable_const (meas_spent c.meas _))

theorem meas_done (hm : 0 ≤ M) : Measurable (done X M) :=
  measurable_to_countable' (c.event hm)

theorem swap_event (hm : 0 ≤ M) {i j n : ℕ} (hi : i < n) (hj : j < n) :
    done X M (swap i j w) = n ↔ done X M w = n := by
  simp only [c.done_eq _ hm,spent,swap_sum hi hj,swap_sum (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)]

theorem meas_stopped (hm : 0 ≤ M) {Z : α → ℝ} (mz : Measurable Z) :
    Measurable (stopped X Z M) := by
  have m : Measurable (fun p : (ℕ → α) × ℕ => avg Z p.2 p.1) :=
    measurable_from_prod_countable fun n => meas_avg mz n
  exact m.comp (measurable_id.prodMk (c.meas_done hm))

end Cost

end
end FirstBatch.V
