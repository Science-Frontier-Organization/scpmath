import FirstBatch.VI.Sweep

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! Replace structured control by a stack of pending instructions.
Each case below is one rule of a Turing machine. The stack is a
program location, taken from a fixed finite set. -/
variable {σ : Type} {n w : ℕ} {x : Tape n} {p q r : State σ w}
  {t u : List (Fin n)} {a b : Cmd σ} {l k : List (Cmd σ)}

inductive Next (s : σ) (v : View) :
    List (Cmd σ) → Option Bool → σ → List (Cmd σ) → Edit → Prop
  | act (f : σ → View → σ × Edit) (l) :
      Next s v (.act f :: l) none (f s v).1 l (f s v).2
  | probe (f : σ → Bool → σ) (l b) :
      Next s v (.probe f :: l) (some b) (f s b) l (retain v)
  | seq (a b l) : Next s v (.seq a b :: l) none s (a :: b :: l) (retain v)
  | pos {g : σ → View → Bool} (a b l) : g s v = true →
      Next s v (.cond g a b :: l) none s (a :: l) (retain v)
  | neg {g : σ → View → Bool} (a b l) : g s v = false →
      Next s v (.cond g a b :: l) none s (b :: l) (retain v)
  | stop {g : σ → View → Bool} (a l) : g s v = false →
      Next s v (.loop g a :: l) none s l (retain v)
  | step {g : σ → View → Bool} (a l) : g s v = true →
      Next s v (.loop g a :: l) none s (a :: .loop g a :: l) (retain v)
  | left (a b l) : Next s v (.pick a b :: l) none s (a :: l) (retain v)
  | right (a b l) : Next s v (.pick a b :: l) none s (b :: l) (retain v)

inductive Reply (x : Tape n) (i : ℕ) : Option Bool → List (Fin n) → Prop
  | silent : Reply x i none []
  | read : Reply x i (some (bits x i)) (ask n i)

inductive Path (x : Tape n) : List (Cmd σ) → State σ w → List (Fin n) → Prop
  | done (p) : Path x [] p []
  | move {p : State σ w} {l ans s k e t u} :
      Next p.aux (p.see n) l ans s k e → Reply x (addressOf p.addr) ans t →
      Path x k (p.go s e) u → Path x l p (t ++ u)

theorem stay {p : State σ w}
    (step : Next p.aux (p.see n) l none p.aux k (retain (p.see n)))
    (h : Path x k p t) : Path x l p t :=
  Path.move step .silent (by rw [go_stay]; exact h)

theorem enter (h : Run x a p q t) (rest : Path x l q u) :
    Path x (a::l) p (t ++ u) := by
  induction h generalizing l u with
  | act => exact .move (.act ..) .silent rest
  | @probe f p =>
    refine .move (.probe f _ _) .read ?_
    rw [go_stay]
    exact rest
  | seq _ _ ih jh =>
    rw [List.append_assoc]
    exact stay (.seq ..) (ih (jh rest))
  | pos e _ ih => exact stay (.pos _ _ _ e) (ih rest)
  | neg e _ ih => exact stay (.neg _ _ _ e) (ih rest)
  | stop e => exact stay (.stop _ _ e) rest
  | step e _ _ ih jh =>
    rw [List.append_assoc]
    exact stay (.step _ _ e) (ih (jh rest))
  | left _ ih => exact stay (.left ..) (ih rest)
  | right _ ih => exact stay (.right ..) (ih rest)

inductive Finish (x : Tape n) : List (Cmd σ) → State σ w → List (Fin n) → Prop
  | nil (p) : Finish x [] p []
  | cons {a l p q t u} : Run x a p q t → Finish x l q u → Finish x (a::l) p (t ++ u)

theorem backward_one {ans s e} (j : Next p.aux (p.see n) l ans s k e)
    (b : Reply x (addressOf p.addr) ans t) (z : Finish x k (p.go s e) u) :
    Finish x l p (t ++ u) := by
  cases j <;> cases b
  all_goals try rw [List.nil_append]
  all_goals try rw [go_stay] at z
  case act => exact .cons (.act ..) z
  case probe => exact .cons (.probe ..) z
  case seq =>
    cases z with
    | cons h m =>
      cases m with
      | cons i v =>
        rw [← List.append_assoc]
        exact .cons (.seq h i) v
  case pos e =>
    cases z with
    | cons h m => exact .cons (.pos e h) m
  case neg e =>
    cases z with
    | cons h m => exact .cons (.neg e h) m
  case stop e => exact .cons (.stop e) z
  case step e =>
    cases z with
    | cons h m =>
      cases m with
      | cons i v =>
        rw [← List.append_assoc]
        exact .cons (.step e h i) v
  case left =>
    cases z with
    | cons h m => exact .cons (.left h) m
  case right =>
    cases z with
    | cons h m => exact .cons (.right h) m

theorem finish (h : Path x l p t) : Finish x l p t := by
  induction h with
  | done => exact .nil _
  | move j b _ ih => exact backward_one j b ih

theorem singleton : Path x [a] p t ↔ ∃ q, Run x a p q t := by
  constructor
  · intro h
    cases finish h with
    | cons z k =>
      cases k
      rw [List.append_nil]
      exact ⟨_,z⟩
  · rintro ⟨q,h⟩
    simpa only [List.append_nil] using enter h (.done q)

#print axioms singleton
end FirstBatch.VI.Sweep
