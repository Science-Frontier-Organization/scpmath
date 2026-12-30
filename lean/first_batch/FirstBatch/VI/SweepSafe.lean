import FirstBatch.VI.SweepStack

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


/-! Inductive termination includes the failure case and *both* arms of
nondeterministic choice. The sequential continuation is required only
for states at which the first command actually completes. -/

variable {σ : Type} {w n : ℕ} {x : Tape n} {p q : State σ w} {c d : Cmd σ}
    {t : List (Fin n)}

inductive Safe (x : Tape n) : Cmd σ → State σ w → Prop
  | act (f p) : Safe x (.act f) p
  | probe (f p) : Safe x (.probe f) p
  | fail (p) : Safe x .fail p
  | seq {a b p} : Safe x a p →
      (∀ q t, Run x a p q t → Safe x b q) → Safe x (.seq a b) p
  | pos {p : State σ w} {g : σ → View → Bool} {a b} :
      g p.aux (p.see n) = true → Safe x a p → Safe x (.cond g a b) p
  | neg {p : State σ w} {g : σ → View → Bool} {a b} :
      g p.aux (p.see n) = false → Safe x b p → Safe x (.cond g a b) p
  | stop {p : State σ w} {g : σ → View → Bool} {a} :
      g p.aux (p.see n) = false → Safe x (.loop g a) p
  | step {p : State σ w} {g : σ → View → Bool} {a} :
      g p.aux (p.see n) = true → Safe x a p →
      (∀ q t, Run x a p q t → Safe x (.loop g a) q) → Safe x (.loop g a) p
  | pick {p a b} : Safe x a p → Safe x b p → Safe x (.pick a b) p

theorem Run.safe (v : Run x c p q t) (dc : c.det = true) : Safe x c p := by
  induction v with
  | act => exact .act ..
  | probe => exact .probe ..
  | seq l _ ih jh =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp dc
    refine .seq (ih da) ?_
    intro r u a
    obtain ⟨rfl,_⟩ := l.unique da a
    exact jh db
  | pos h _ ih => exact .pos h (ih (Bool.and_eq_true_iff.mp dc).1)
  | neg h _ ih => exact .neg h (ih (Bool.and_eq_true_iff.mp dc).2)
  | stop e => exact .stop e
  | step e l _ ih jh =>
    refine .step e (ih dc) ?_
    intro r u a
    obtain ⟨rfl,_⟩ := l.unique dc a
    exact jh dc
  | left | right => cases dc

theorem Safe.after (v : Run x c p q t) (h : c.det = true) (s : Safe x d q) :
    Safe x (c ⨾ d) p := by
  refine .seq (v.safe h) ?_
  intro r u a
  obtain ⟨rfl,_⟩ := v.unique h a
  exact s

theorem Safe.branch {g : σ → View → Bool}
    (h : Safe x (if g p.aux (p.see n) then c else d) p) :
    Safe x (.cond g c d) p := by
  split at h
  · exact .pos ‹_› h
  · exact .neg (by simpa using ‹¬ g p.aux (p.see n) = true›) h

/-- The relation is oriented with the next state *below* the current
one so that accessibility means that no infinite sequence of steps exists. -/
inductive Down (x : Tape n) :
    List (Cmd σ) × State σ w → List (Cmd σ) × State σ w → Prop
  | move {p : State σ w} {l ans s k e t} :
      Next p.aux (p.see n) l ans s k e → Reply x (addressOf p.addr) ans t →
      Down x (k,p.go s e) (l,p)

def Ends (x : Tape n) (l : List (Cmd σ)) (p : State σ w) := Acc (Down x) (l,p)

lemma Ends.intro {l : List (Cmd σ)}
    (h : ∀ ans s k e t, Next p.aux (p.see n) l ans s k e →
      Reply x (addressOf p.addr) ans t → Ends x k (p.go s e)) : Ends x l p := by
  constructor
  intro v a
  cases a with
  | move g r => exact h _ _ _ _ _ g r

#print axioms Run.safe
end FirstBatch.VI.Sweep
