import WordMachine

/- Exact traces for whole rounds, including the internal steps of guards. -/
namespace Phase7B.Uniform.Program
variable (P : Program) {n : Nat}

inductive Macro (x : Tape n) : P.Q n → List (Fin n) → Prop
 | done : Macro x (P.yesState n) []
 | go {q v r} : P.active n q →
   Macro x (P.next n q v (P.guard.eval x (P.env n q v))) r →
   Macro x q (trace (P.code n q v) ++ r)

def rest (q : P.Q n) (v : P.V n) (j : P.PC n) := (P.code n q v).drop j.val

theorem at_tick (q : P.Q n) (v : P.V n) (j : P.PC n) (w : Tick n P.C.Ctrl)
    (h : (P.code n q v)[j.val]? = some w) :
    P.rest q v j = w :: P.rest q v (P.inc n j) := by
  obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp h
  have hi : j.val+1 ≤ P.C.bound n := Nat.le_trans l (P.C.count n (P.env n q v))
  simp only [rest, inc, Nat.min_eq_left hi]
  exact (List.drop_eq_getElem_cons l).trans (by rw [e])

theorem at_end (q : P.Q n) (v : P.V n) (j : P.PC n)
    (h : (P.code n q v)[j.val]? = none) : P.rest q v j = [] :=
  List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp h)

def Post (x : Tape n) (s : P.State n) (t : List (Fin n)) : Prop :=
  match s with
  | .inl q => P.Macro x q t
  | .inr (q,v,j,a) =>
      ∃ r, t=trace (P.rest q v j)++r ∧
        P.Macro x (P.next n q v (P.C.out (execute x a (P.rest q v j)))) r

theorem entry {q : P.Q n} (x : Tape n) (v : P.V n) {t}
    (ha : P.active n q) (hb : P.Post x (.inr (q,v,P.pc0 n,P.C.init)) t) :
    P.Macro x q t := by
  obtain ⟨r,h,e⟩ := hb
  simp only [rest,pc0,List.drop_zero] at h e
  have eq : P.C.out (execute x P.C.init (P.code n q v)) = P.guard.eval x (P.env n q v) :=
    compile_ok _ _ _
  rw [eq] at e
  rw [h]
  exact .go ha e

theorem sound {x : Tape n} {s t} (h : (P.system n).Run x s t) : P.Post x s t := by
  induction h with
  | @done a h =>
    change a = .inl (P.yesState n) at h
    subst a
    exact Macro.done
  | @silent a b t h _ ih =>
    change P.silent n a b at h
    rcases a with q | ⟨q,v,j,a⟩
    · obtain ⟨ha,v,rfl⟩ := h
      exact P.entry x v ha ih
    · simp only [silent] at h
      cases he : (P.code n q v)[j.val]? with
      | none =>
        rw [he] at h
        simp only at h
        subst b
        exact ⟨t,by rw [P.at_end _ _ _ he]; rfl,by rw [P.at_end _ _ _ he]; exact ih⟩
      | some w =>
        rw [he] at h
        cases w with
        | query => exact False.elim h
        | localOp f =>
          simp only at h
          subst b
          obtain ⟨r,u,z⟩ := ih
          exact ⟨r,by rw [P.at_tick _ _ _ _ he]; exact u,by rw [P.at_tick _ _ _ _ he]; exact z⟩
  | @probe a b t i h _ ih =>
    change P.probe n a i (x i) b at h
    rcases a with q | ⟨q,v,j,a⟩
    · exact False.elim h
    · simp only [probe] at h
      cases he : (P.code n q v)[j.val]? with
      | none =>
        rw [he] at h
        exact False.elim h
      | some w =>
        rw [he] at h
        cases w with
        | localOp => exact False.elim h
        | query k f =>
          have hi : i=k ∧ b=.inr (q,v,P.inc n j,f (x i) a) := h
          obtain ⟨rfl,rfl⟩ := hi
          obtain ⟨r,u,z⟩ := ih
          exact ⟨r,by rw [P.at_tick _ _ _ _ he]; exact congrArg (List.cons i) u,
            by rw [P.at_tick _ _ _ _ he]; exact z⟩

theorem perform {x : Tape n} (q : P.Q n) (v : P.V n) {r} (j : P.PC n) (a : P.C.Ctrl)
    (s : Items n P.C.Ctrl) (eq : P.rest q v j = s)
    (u : (P.system n).Run x (.inl (P.next n q v (P.C.out (execute x a s)))) r) :
    (P.system n).Run x (.inr (q,v,j,a)) (trace s ++ r) := by
  induction s generalizing j a with
  | nil =>
    cases he : (P.code n q v)[j.val]? with
    | none =>
      apply System.Run.silent (b:=.inl (P.next n q v (P.C.out a))) _ u
      simp only [system,silent,he,Tick.step]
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
        simp only [system,silent,he,Tick.step]
      | query i f =>
        apply System.Run.probe (i:=i) _ nextStep
        simp [system,probe,he,Tick.step]

theorem complete {x : Tape n} {q t} (h : P.Macro x q t) :
    (P.system n).Run x (.inl q) t := by
  induction h with
  | done => exact .done rfl
  | @go q v r ha _ ih =>
    apply System.Run.silent (b:=.inr (q,v,P.pc0 n,P.C.init))
    · exact ⟨ha,v,rfl⟩
    · apply P.perform q v (P.pc0 n) P.C.init (P.code n q v)
      · rfl
      · have eq : P.C.out (execute x P.C.init (P.code n q v)) =
             P.guard.eval x (P.env n q v) := compile_ok _ _ _
        rw [eq]
        exact ih

theorem exact_trace (x : Tape n) (q : P.Q n) (t) :
    (P.system n).Run x (.inl q) t ↔ P.Macro x q t := ⟨fun h => P.sound h, P.complete⟩

#print axioms exact_trace

end Phase7B.Uniform.Program
