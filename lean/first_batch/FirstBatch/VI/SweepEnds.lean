import FirstBatch.VI.SweepSafe

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


variable {σ : Type} {w n : ℕ} {x : Tape n} {p : State σ w} {c : Cmd σ}
    {l : List (Cmd σ)}

theorem Safe.ends (v : Safe x c p)
    (rest : ∀ q t, Run x c p q t → Ends x l q) :
    Ends x (c::l) p := by
  induction v generalizing l with
  | act =>
    apply Ends.intro
    intro ans s k e t j _
    cases j
    exact rest _ _ (.act ..)
  | probe =>
    apply Ends.intro
    intro ans s k e t j r
    cases j
    cases r
    rw [go_stay]
    exact rest _ _ (.probe ..)
  | fail =>
    apply Ends.intro
    intro ans s k e t j _
    cases j
  | seq _ _ ih jh =>
    apply Ends.intro
    intro ans s k e t j _
    cases j
    rw [go_stay]
    exact ih (fun q t a => jh q t a (fun _ _ b => rest _ _ (.seq a b)))
  | pos h _ ih =>
    apply Ends.intro
    intro ans s k e t j _
    cases j with
    | pos =>
      rw [go_stay]
      exact ih (fun _ _ a => rest _ _ (.pos h a))
    | neg => simp_all
  | neg h _ ih =>
    apply Ends.intro
    intro ans s k e t j _
    cases j with
    | neg =>
      rw [go_stay]
      exact ih (fun _ _ b => rest _ _ (.neg h b))
    | pos => simp_all
  | stop h =>
    apply Ends.intro
    intro ans s k e t j _
    cases j with
    | stop =>
      rw [go_stay]
      exact rest _ _ (.stop h)
    | step => simp_all
  | step h _ _ ih jh =>
    apply Ends.intro
    intro ans s k e t j _
    cases j with
    | stop => simp_all
    | step =>
      rw [go_stay]
      exact ih (fun q t a => jh q t a (fun _ _ b => rest _ _ (.step h a b)))
  | pick _ _ ih jh =>
    apply Ends.intro
    intro ans s k e t j _
    cases j with
    | left =>
      rw [go_stay]
      exact ih (fun _ _ a => rest _ _ (.left a))
    | right =>
      rw [go_stay]
      exact jh (fun _ _ b => rest _ _ (.right b))

theorem Safe.terminates (v : Safe x c p) : Ends x [c] p := by
  apply v.ends
  intro q _ _
  apply Ends.intro
  intro ans s k e t j _
  cases j

#print axioms Safe.terminates
end FirstBatch.VI.Sweep
