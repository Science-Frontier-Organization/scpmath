import Mathlib.Logic.Relation
import FirstBatch.VI.TwoWay
import FirstBatch.VI.SweepBits
import FirstBatch.VI.SweepPass

/-!
# A local implementation of an indexed read on a two-way input tape

Save the work head by marking its cell. On the first sweep subtract one
from the address into a spare register. Subsequent sweeps decrement that
register. Each successful subtraction advances the input head by one.
Borrow at the far end says that the old number was zero. Reading the end
marker returns false. Rewind the two heads and use the recorded answer
to implement the selected transition of the simulated machine. Before
resuming, obtain the length bit by counting input cells into the same
scratch register. No transition sees a preloaded length bit.
-/
namespace FirstBatch.VI.Textbook.Shuttle
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

inductive Mode where
  | entry
  | left (first : Bool) (answer : Option Bool)
  | scan (first borrow : Bool)
  | home (answer again : Bool)
  | charge (answer clear carry : Bool)
  | down (answer : Bool)
  | seek (answer : Bool)
  | issue (answer : Bool)

theorem modes : Finite Mode := by
  let f : Mode → Fin 8 × Bool × Bool × Option Bool
    | .entry => (0,false,false,none)
    | .left i a => (1,i,false,a)
    | .scan i b => (2,i,false,some b)
    | .home b r => (3,b,r,none)
    | .charge b z c => (4,b,z,some c)
    | .down b => (5,b,false,none)
    | .seek b => (6,b,false,none)
    | .issue b => (7,b,false,none)
  exact Finite.of_injective f (by intro q r; cases q <;> cases r <;> simp [f])

abbrev Ctrl (A : Machine) := Fin (A.controls+1) × Mode

theorem ctrl_finite (A : Machine) : Finite (Ctrl A) := by
  letI := modes
  letI := Fintype.ofFinite Mode
  unfold Ctrl
  infer_instance

variable {c : ℕ}

def keep (q : Fin (c+1)) (m : Mode) (v : Seen)
    (d : Motion := .stay) (u : Motion := .stay) : Edit (Fin (c+1) × Mode) :=
  ⟨(q,m),v.cell.work,v.cell.address,v.mark,v.count,d,u⟩

def turn (q : Fin (c+1)) (v : Seen) (first borrow : Bool) : Edit (Fin (c+1) × Mode) :=
  let a := if first then v.cell.address else v.count
  let b := borrow && !a
  let d := if borrow then !a else a
  let e := if v.cell.right then
      if b || v.last then keep q (.left false (some v.bit)) v
      else keep q (.left false none) v .stay .right
    else keep q (.scan first b) v .right
  {e with count := d}

def resume (r : Rule c) (v : Seen) : Edit (Fin (c+1) × Mode) :=
  ⟨(r.dest,.entry),r.writeWork,r.writeAddress,v.mark,v.count,r.move,.stay⟩

def allowed (A : Machine) (q : Fin (A.controls+1)) (v : View) (b : Bool)
    (r : Rule A.controls) : Prop :=
  r ∈ A.rules ∧ r.source = q ∧ r.see = v ∧ (r.answer = none ∨ r.answer = some b)

def charge (q : Fin (c+1)) (v : Seen) (b z g : Bool) : Edit (Fin (c+1) × Mode) :=
  let a := if z then false else (g && v.count)
  let r := if z then false else if g then !v.count else v.count
  let e := if v.cell.right then keep q (.down b) v else keep q (.charge b z a) v .right
  {e with count := r}

def useCount (v : Seen) : View := {v.cell with lengthBit := v.count}

def afterRewind (b r : Bool) : Mode :=
  if r then .seek b else .charge b true false

def next (A : Machine) (q : Ctrl A) (v : Seen) (e : Edit (Ctrl A)) : Prop :=
  match q.2 with
  | .entry => e = {keep q.1 (.left true none) v with mark := true}
  | .left f a =>
    e = if v.cell.left then keep q.1 (a.elim (.scan f true) (fun b => Mode.home b false)) v
        else keep q.1 (.left f a) v .left
  | .scan f b => e = turn q.1 v f b
  | .home b r =>
    e = if v.first then keep q.1 (afterRewind b r) v else keep q.1 (.home b r) v .stay .left
  | .charge b z g => e = charge q.1 v b z g
  | .down b =>
    e = if v.cell.left then
      if v.last then keep q.1 (.home b true) v
      else keep q.1 (.charge b false true) v .stay .right
    else keep q.1 (.down b) v .left
  | .seek b =>
    e = if v.mark then {keep q.1 (.issue b) v with mark := false}
        else keep q.1 (.seek b) v .right
  | .issue b => ∃ r, allowed A q.1 (useCount v) b r ∧ e = resume r v

def table (A : Machine) : TM (Ctrl A) where
  multiplier := A.multiplier
  start := (0,.entry)
  final q := q.1 ∈ A.accepting ∧ q.2 = .entry
  delta := next A

/-- The table cannot distinguish any two length tracks. -/
theorem blind (A : Machine) (q : Ctrl A) (v : Seen) (e : Edit (Ctrl A)) (a : Bool) :
    (table A).delta q {v with cell := {v.cell with lengthBit := a}} e ↔
      (table A).delta q v e := by
  obtain ⟨q,m⟩ := q
  cases m <;> rfl

theorem deterministic {A : Machine} (h : Sweep.Deterministic A) : (table A).Det := by
  rintro ⟨q,m⟩ v e f
  change next A (q,m) v e → next A (q,m) v f → _
  cases m <;> simp only [next]
  all_goals try exact fun a b => a.trans b.symm
  rintro ⟨r,⟨hr,er,vr,ar⟩,rfl⟩ ⟨s,⟨hs,es,vs,as'⟩,rfl⟩
  obtain ⟨a,j⟩ := h r hr s hs (er.trans es.symm) (vr.trans vs.symm)
  have eq : r.answer = s.answer := by
    rcases ar with ar|ar <;> rcases as' with z|z <;> simp_all only [ar,z,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,Bool.true_eq_false]
  rw [j eq]

variable {A : Machine} {n : ℕ} {x : Tape n}

abbrev S (A : Machine) (n : ℕ) := (table A).State n
def Wins (x : Tape n) (p : S A n) : Prop := ∃ k, (table A).Run x k p

/-- A deterministic segment before the actual branch. Tracking the number
of remaining steps also excludes spurious acceptance through a cycle. -/
structure Flow (x : Tape n) (p q : S A n) : Prop where
  path : Relation.ReflTransGen ((table A).Step x) p q
  intro : Wins x q → Wins x p
  elim : ∀ {k}, (table A).Run x k p → ∃ j ≤ k, (table A).Run x j q

theorem same (x : Tape n) (p : S A n) : Flow x p p :=
  ⟨.refl,id,fun h => ⟨_,le_rfl,h⟩⟩

theorem Flow.then_do {p q r : S A n} (a : Flow x p q) (b : Flow x q r) : Flow x p r := by
  refine ⟨a.path.trans b.path,fun h => a.intro (b.intro h),?_⟩
  intro k h
  obtain ⟨i,hi,u⟩ := a.elim h
  obtain ⟨j,hj,z⟩ := b.elim u
  exact ⟨j,hj.trans hi,z⟩

theorem one {p q : S A n} (live : ¬ (table A).final p.ctrl) (e : Edit (Ctrl A))
    (only : ∀ e', next A p.ctrl (p.see x) e' ↔ e' = e) (toQ : p.go e = q) :
    Flow x p q := by
  have hstep : (table A).Step x p q := ⟨live,e,(only e).mpr rfl,toQ⟩
  refine ⟨.single hstep,fun ⟨k,h⟩ => ⟨k+1,.step hstep h⟩,?_⟩
  intro k h
  cases h with
  | done z => exact False.elim (live z)
  | @step _ t j g y =>
    obtain ⟨_,e',a,b⟩ := g
    have eq := (only e').mp a
    subst e'
    exact ⟨j,Nat.le_succ _,(b.symm.trans toQ) ▸ y⟩

theorem stay {w : ℕ} (a : Bits w) (i : Fin w) : write a i (a i) = a := by
  funext j
  by_cases b : j = i <;> simp [write,b]

theorem retained (x : Tape n) (p : S A n) (m : Mode) (d u : Motion) :
    p.go (keep p.ctrl.1 m (p.see x) d u) =
    {p with ctrl := (p.ctrl.1,m), head := headStep p.head d, pos := headStep p.pos u} := by
  simp only [Cfg.go,keep,Cfg.see,stay]

end FirstBatch.VI.Textbook.Shuttle
