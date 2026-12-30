import FirstBatch.V.Adaptive

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

/-! §2.1. A canonical encoding of an actually observed history.
Time 0 together with value 0 stands for an unanswered query.
A success at time t > 0 carrying outcome 0 is kept distinct. -/
namespace Online
open scoped unitInterval

abbrev Effort := ℕ → ℕ

def entry (x : Case) (n : ℕ) : Case := if hit x.1 n then x else (0,0)

def fill (r : ℕ × Option I) : Case :=
  match r.2 with
  | none => (0,0)
  | some y => (r.1,y)

theorem entry_record (x : Case) (n : ℕ) : entry x n = fill (record x n) := by
  by_cases h : hit x.1 n
  · simp only [entry,fill,record,billed,if_pos h]
  · simp only [entry,fill,record,if_neg h]

def view (w : Path) (n : Effort) : Path := fun i => (entry (w i).1 (n i), (w i).2)

theorem view_records (w : Path) (n : Effort) :
    seeds w (view w n) ∧ ∀ i, matchAt w (view w n) i (n i) := by
  refine ⟨fun _ => rfl,fun i => ?_⟩
  by_cases h : hit (w i).1.1 (n i)
  · simp only [matchAt,view,entry,if_pos h]
  · simp [matchAt,view,entry,record,billed,h,show ¬hit 0 (n i) by simp [hit]]

theorem view_eq {w v : Path} {n : Effort} (s : seeds w v)
    (h : ∀ i, matchAt w v i (n i)) : view v n = view w n := by
  funext i
  simp only [view,entry_record,s i]
  exact congrArg (fun r => (fill r,(w i).2)) (h i)

def paid (w : Path) (n : Effort) : Effort := fun i => billed (time w i) (n i)

theorem view_paid (w : Path) (n : Effort) : view w (paid w n) = view w n := by
  funext i
  simp only [view,paid,time,entry_record,record_billed]

theorem view_meas {g : α → Path} {n : α → Effort}
    (hg : Measurable g) (hn : Measurable n) : Measurable fun a => view (g a) (n a) := by
  apply measurable_pi_lambda
  intro i
  have h := (measurable_pi_apply i).comp hg
  have b : MeasurableSet {a | hit (g a i).1.1 (n a i)} :=
    (measurableSet_lt measurable_const h.fst.fst).inter
      (measurableSet_le h.fst.fst ((measurable_pi_apply i).comp hn))
  exact (Measurable.ite b h.fst measurable_const).prodMk h.snd

theorem paid_meas {g : α → Path} {n : α → Effort}
    (hg : Measurable g) (hn : Measurable n) : Measurable fun a => paid (g a) (n a) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_of_countable (fun z : ℕ × ℕ => billed z.1 z.2)).comp
    (((measurable_pi_apply i).comp hg).fst.fst.prodMk ((measurable_pi_apply i).comp hn))

/-- Only the past view is given to each decision, never the latent path. -/
structure Rule where
  next : ℕ → Path → Effort
  result : Path → ℝ
  meas_next : ∀ t, Measurable (next t)
  meas_result : Measurable result

namespace Rule
variable (r : Rule)

def run (w : Path) : ℕ → Effort
  | 0 => fun _ => 0
  | t+1 => r.next t (view w (run w t))

def read (t : ℕ) (w : Path) := view w (r.run w t)

def report (B : ℝ) (w : Path) := r.result (r.read ⌊B⌋₊ w)

lemma run_meas (t : ℕ) : Measurable fun w => r.run w t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (r.meas_next t).comp (view_meas measurable_id ih)

lemma read_meas (t : ℕ) : Measurable (r.read t) :=
  view_meas measurable_id (r.run_meas t)

lemma report_meas (B : ℝ) : Measurable (r.report B) :=
  r.meas_result.comp (r.read_meas _)

structure Legal (D : Cap) : Prop where
  mono : ∀ w i, Monotone fun t => r.run w t i
  unit : ∀ w t n, (∑ i ∈ range n, r.run w (t+1) i) ≤ (∑ i ∈ range n, r.run w t i)+1
  cap : ∀ w t i, inCap D (r.run w t i)
  stop : ∀ w t, paid w (r.run w t) = r.run w t

/-- A legal protocol of this form is in the minimax policy class. -/
def adaptiveRule {D : Cap} (B : ℝ) (h : r.Legal D) :
    Adaptive D B (r.report B) where
  clock t w := r.run w t
  initial _ _ := rfl
  meas t i := (measurable_pi_apply i).comp (r.run_meas t)
  mono := h.mono
  step t w := h.unit w t
  cap t w := h.cap w t
  causal t w v s e g := by
    change r.next t (view v (r.run v t)) = r.next t (view w (r.run w t))
    rw [e,view_eq s g]
  measurable := r.report_meas B
  result w v s e g := by
    unfold report read
    rw [e,view_eq s g]
end Rule
end Online

end
end FirstBatch.V
