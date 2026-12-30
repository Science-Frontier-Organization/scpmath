import FirstBatch.VI.HaltTotal

/-! # Finite probe traces without an acceptance requirement -/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P T : Program} {R : Rules} {q m s : ℕ}

/-- A finite (possibly empty) sequence of whole rounds, with no final test. -/
inductive Prefix (R : Rules) (x : Tape n) : ℕ → List (Fin n) → Prop
  | stop (q) : Prefix R x q []
  | go {q v t} : q < R.cap n → live q → v < R.choices n →
      Prefix R x (R.jump x q v) t → Prefix R x q (R.reads n q v ++ t)

lemma prefix_overflow (h : ¬q < R.cap n) : Prefix R x q t ↔ t = [] := by
  constructor
  · intro p
    cases p with
    | stop => rfl
    | go hq => exact (h hq).elim
  · rintro rfl
    exact .stop _

lemma prefix_two : Prefix R x 2 t ↔ t = [] := by
  constructor
  · intro p
    cases p with
    | stop => rfl
    | go _ a => exact (a.2 rfl).elim
  · rintro rfl
    exact .stop _

lemma clipped (q : P.Q n) (v : P.V n) :
    Prefix (ordinary P) x (P.next n q v (P.guard.eval x (P.env n q v))).val t ↔
    Prefix (ordinary P) x ((ordinary P).jump x q.val v.val) t := by
  let d := (ordinary P).jump x q.val v.val
  change Prefix (ordinary P) x
    (if h : d < P.cap n then (⟨d,h⟩ : P.Q n) else P.noState n).val t ↔ _
  split
  · exact Iff.rfl
  next h => exact prefix_two.trans (prefix_overflow h).symm

theorem Compiled.prefix (c : Compiled P T) (p : Prefix (ordinary T) x s t)
    (l : Linked P n s m q) : Prefix (ordinary P) x q t := by
  induction p generalizing q m with
  | stop => exact .stop _
  | @go s v t _ a hv z ih =>
    have ha := l.active.mp a
    have e := c.jump (x:=x) (v:=v) l ha
    by_cases hn : m = 0
    · rw [if_pos hn] at e
      rw [e,prefix_two] at z
      rw [c.timeout ((l.data ha).1.trans hn),z]
      exact .stop _
    rw [if_neg hn,destination] at e
    rw [c.reads l ha (by omega)]
    rw [c.choices] at hv
    apply Prefix.go l.small ha hv
    by_cases hq : (ordinary P).jump x q v < P.cap n
    · rw [if_pos hq] at e
      rw [e] at ih
      exact ih (linked hq _)
    rw [if_neg hq] at e
    rw [e,prefix_two] at z
    rw [z]
    exact .stop _

/-- Accepting all states gives exactly finite prefixes of actual runs.
It neither adds nor drops any step of the transition relation. -/
def free (P : Program) (n : ℕ) : System n (P.State n) :=
  { P.system n with final := fun _ => True }

lemma trim {u : P.State n} (p : (free P n).Run x u (t++w)) :
    (free P n).Run x u t := by
  generalize eq : t++w = z at p
  induction p generalizing t with
  | done =>
    cases t with
    | nil => exact .done trivial
    | cons => contradiction
  | silent e _ ih => exact .silent e (ih eq)
  | probe e _ ih =>
    cases t with
    | nil => exact .done trivial
    | cons i t =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      exact .probe e (ih h)

end FirstBatch.VI.Halt
