import FirstBatch.V.ObservableAction

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Online
open scoped unitInterval

/-! An observer gets one answer per tick. A zero answer is a miss or
an idle tick (the action is known). Nonzero answers carry a first hit.
The stream of independent auxiliary seeds can be drawn at time zero. -/
abbrev Frame := Effort × Path
abbrev Tape := (ℕ → I) × (ℕ → Case)

def blank (z : ℕ → I) : Frame := (fun _ => 0,fun i => ((0,0),z i))

def accept (s : Frame) (a : ℕ) (y : Case) : Frame :=
  (increment s.1 a, fun i => (if a = i+1 then y else (s.2 i).1,(s.2 i).2))

theorem accept_meas {s : α → Frame} {a : α → ℕ} {y : α → Case}
    (hs : Measurable s) (ha : Measurable a) (hy : Measurable y) :
    Measurable fun x => accept (s x) (a x) (y x) := by
  have u (i : ℕ) : MeasurableSet {x | a x = i+1} := ha (measurableSet_singleton _)
  apply Measurable.prodMk <;> apply measurable_pi_lambda <;> intro i
  · have m := (measurable_pi_apply i).comp hs.fst
    exact Measurable.ite (u i) (m.add_const _) m
  · have m := (measurable_pi_apply i).comp hs.snd
    exact (Measurable.ite (u i) hy m.fst).prodMk m.snd

namespace Rule
variable (r : Rule) {D : Cap}

def frame (t : ℕ) (w : Path) : Frame := (r.run w t,r.read t w)

lemma frame_meas (t : ℕ) : Measurable (r.frame t) :=
  (r.run_meas t).prodMk (r.read_meas t)

def answer (t : ℕ) (w : Path) : Case :=
  match r.chooseAt w t with
  | 0 => (0,0)
  | i+1 => (r.read (t+1) w i).1

lemma answer_meas (t : ℕ) : Measurable (r.answer t) := by
  let response : Path × ℕ → Case := fun x =>
    match x.2 with
    | 0 => (0,0)
    | i+1 => (x.1 i).1
  have mr : Measurable response := by
    apply measurable_from_prod_countable
    intro a
    cases a with
    | zero => exact measurable_const
    | succ i => exact (measurable_pi_apply i).fst
  exact mr.comp ((r.read_meas _).prodMk ((r.decision_meas t).comp (r.frame_meas t)))

/-- First arrival is the only time an answer contains a value. -/
theorem first_reveal (h : r.Legal D) {w : Path} {i t : ℕ} (e : r.chooseAt w t = i+1) :
    r.answer t w = if time w i = r.run w t i+1 then (w i).1 else (0,0) := by
  obtain ⟨a,b⟩ := r.fresh h e
  have k : hit (w i).1.1 (r.run w (t+1) i) ↔ time w i = r.run w t i+1 := by
    unfold hit time at *
    omega
  rw [answer,e]
  change entry (w i).1 (r.run w (t+1) i) = _
  rw [entry,if_congr k rfl rfl]

theorem advance (h : r.Legal D) (w : Path) (t : ℕ) :
    accept (r.frame t w) (r.chooseAt w t) (r.answer t w) = r.frame (t+1) w := by
  refine Prod.ext (r.update h w t) ?_
  funext i
  change ((if r.chooseAt w t = i+1 then r.answer t w else (r.read t w i).1),
    (r.read t w i).2) = r.read (t+1) w i
  by_cases e : r.chooseAt w t = i+1
  · rw [if_pos e,answer,e]
    rfl
  · have a := congrFun (r.update h w t) i
    rw [increment,if_neg e] at a
    rw [if_neg e]
    simp only [read,view,a]

def tape (w : Path) : Tape := (fun i => (w i).2,fun t => r.answer t w)

lemma tape_meas : Measurable r.tape :=
  (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).snd)).prodMk
    (measurable_pi_lambda _ r.answer_meas)

def replay (x : Tape) : ℕ → Frame
  | 0 => blank x.1
  | t+1 => let s := replay x t
           accept s (r.decideAt t s) (x.2 t)

theorem replay_meas (t : ℕ) : Measurable fun x => r.replay x t := by
  induction t with
  | zero =>
    exact measurable_const.prodMk (measurable_pi_lambda _ fun i =>
      measurable_const.prodMk ((measurable_pi_apply i).comp measurable_fst))
  | succ t ih =>
    exact accept_meas ih ((r.decision_meas t).comp ih) ((measurable_pi_apply t).comp measurable_snd)

theorem replay_eq (h : r.Legal D) (w : Path) (t : ℕ) :
    r.replay (r.tape w) t = r.frame t w := by
  induction t with
  | zero =>
    refine Prod.ext rfl ?_
    funext i
    have a : ¬hit (w i).1.1 0 := by unfold hit; omega
    simp only [replay,blank,tape,frame,read,view,entry,run,if_neg a]
  | succ t ih =>
    rw [replay,ih]
    exact r.advance h w t

/-- In particular, padding the input tape after time t is immaterial. -/
theorem replay_prefix {x y : Tape} {t : ℕ} (e : x.1 = y.1)
    (u : ∀ i < t, x.2 i = y.2 i) : r.replay x t = r.replay y t := by
  induction t with
  | zero => rw [replay,replay,e]
  | succ t ih =>
    rw [replay,replay,ih (fun i a => u i (by omega)),u t (by omega)]

#print axioms first_reveal
#print axioms replay_eq
end Rule
end Online

end
end FirstBatch.V
