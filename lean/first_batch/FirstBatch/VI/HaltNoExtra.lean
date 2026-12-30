import FirstBatch.VI.HaltObserve

/-! # No additional probes, also on rejecting and incomplete branches -/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P T : Program}

lemma play (q : P.Q n) (v : P.V n) (j : P.PC n) (a : P.C.Ctrl)
    (s : Items n P.C.Ctrl) (eq : P.rest q v j = s)
    (u : (free P n).Run x (.inl (P.next n q v (P.C.out (execute x a s)))) t) :
    (free P n).Run x (.inr (q,v,j,a)) (trace s ++ t) := by
  induction s generalizing j a with
  | nil =>
    cases he : (P.code n q v)[j.val]? with
    | none =>
      apply System.Run.silent (b:=.inl (P.next n q v (P.C.out a))) _ u
      simp only [free,Program.system,Program.silent,he,Tick.step]
    | some w =>
      rw [P.at_tick _ _ _ _ he] at eq
      contradiction
  | cons w s ih =>
    cases he : (P.code n q v)[j.val]? with
    | none =>
      rw [P.at_end _ _ _ he] at eq
      contradiction
    | some z =>
      rw [P.at_tick _ _ _ _ he] at eq
      obtain ⟨rfl,es⟩ := List.cons.inj eq
      have nextStep := ih (P.inc n j) (Tick.step x a z) es u
      cases z with
      | localOp f =>
        apply System.Run.silent _ nextStep
        simp only [free,Program.system,Program.silent,he,Tick.step]
      | query i f =>
        apply System.Run.probe (i:=i) _ nextStep
        simp [free,Program.system,Program.probe,he,Tick.step]

lemma prefix_run {q : ℕ} (p : Prefix (ordinary P) x q t) (a : P.Q n) (e : a.val=q) :
    (free P n).Run x (.inl a) t := by
  induction p generalizing a with
  | stop => exact .done trivial
  | @go q v t _ ha hv z ih =>
    subst q
    let b : P.V n := ⟨v,hv⟩
    let d := P.next n a b (P.guard.eval x (P.env n a b))
    have h : (free P n).Run x (.inl d) t := by
      by_cases h : (ordinary P).jump x a.val v < P.cap n
      · apply ih d
        change (if h : (ordinary P).jump x a.val v < P.cap n then
          (⟨_,h⟩ : P.Q n) else P.noState n).val = _
        rw [dif_pos h]
      · have := (prefix_overflow h).mp z
        subst t
        exact .done trivial
    have eq : P.C.out (execute x P.C.init (P.code n a b)) = P.guard.eval x (P.env n a b) :=
      compile_ok _ _ _
    change (free P n).Run x (.inl a) (P.guard.queries n (P.env n a b) ++ t)
    rw [←P.trace_code]
    refine .silent (b:=.inr (a,b,P.pc0 n,P.C.init)) ⟨ha,b,rfl⟩ ?_
    apply play a b (P.pc0 n) P.C.init (P.code n a b) rfl
    rw [eq]
    exact h

theorem Compiled.no_extra (c : Compiled P T)
    (h : (free T n).Run x (T.system n).initial t) :
    (free P n).Run x (P.system n).initial t := by
  obtain ⟨u,p⟩ := observe h
  have g := c.prefix p (start P n)
  exact trim (prefix_run g (P.start n) rfl)

end FirstBatch.VI.Halt
