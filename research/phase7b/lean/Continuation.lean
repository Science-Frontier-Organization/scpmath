import PackedSyntax

namespace Phase7B.Probe
open Uniform

variable {n : Nat} {x : Tape n} {R : Rules} {a b c i : Nat} {t u : List (Fin n)}

/- A compulsory segment, including the converse needed for soundness. -/
structure Segment (R : Rules) (x : Tape n) (a b : Nat) (t : List (Fin n)) : Prop where
  add : ∀ {u}, Has R x b u → Has R x a (t++u)
  cut : ∀ {i u}, Goes R x i a u → ∃ j r, j≤i ∧ u=t++r ∧ Goes R x j b r

theorem Segment.nil : Segment R x a a [] :=
  ⟨fun h => h, fun {i u} h => ⟨i,u,Nat.le_refl _,rfl,h⟩⟩

theorem Segment.link (p : Segment R x a b t) (q : Segment R x b c u) :
    Segment R x a c (t++u) := by
  constructor
  · intro z h
    rw [List.append_assoc]
    exact p.add (q.add h)
  · intro i z h
    obtain ⟨j,r,l,rfl,y⟩ := p.cut h
    obtain ⟨k,s,d,rfl,w⟩ := q.cut y
    exact ⟨k,s,Nat.le_trans d l,(List.append_assoc ..).symm,w⟩

theorem Segment.one (ha : a<R.cap n) (al : live a) (hv : 0<R.choices n)
    (ht : ∀ v, R.reads n a v=t) (hb : ∀ v, R.jump x a v=b) :
    Segment R x a b t := by
  constructor
  · rintro u ⟨i,h⟩
    rw [←ht 0]
    exact ⟨_,Goes.go ha al hv (by rw [hb]; exact h : Goes R x i (R.jump x a 0) u)⟩
  · intro i u h
    cases h with
    | done => exact False.elim (al.1 rfl)
    | @go i q v z _ _ _ h =>
      rw [hb] at h
      exact ⟨_,_,Nat.le_succ _,by rw [ht],h⟩

variable {P : Program} {C : Nat → Nat}

def micro (P : Program) (C : Nat → Nat) := flat C P.branching (act P)

theorem at_inner {q v r : Nat} {op : Action}
    (big : peak P n ≤ C n) (hq : q<P.cap n) (hv : v<P.branching n)
    (hr : r≤bound P.guard n) (h : ∀ w, act P (regs n (inner P n q v r) w)=op) :
    Segment (micro P C) x (inner P n q v r) (op.to x) (ask n op.atBit) := by
  refine Segment.one (Nat.lt_of_lt_of_le (packed_fits hq hv hr) big) (pack_live ..)
    (Nat.pow_pos (by omega : 0<n+2)) ?_ ?_
  · intro w
    simp only [micro,flat,h]
  · intro w
    simp only [micro,flat,h]

theorem from_path {q v : Nat} (big : peak P n ≤ C n)
    (hq : q<P.cap n) (hv : v<P.branching n)
    (p : Path x (lower P.guard (regs n q v)) (bound P.guard n) a b t) :
    Segment (micro P C) x (inner P n q v a) (inner P n q v b) t := by
  induction p with
  | stop => exact Segment.nil
  | @go r s t le ok _ ih =>
    have seg := at_inner (x:=x) (op:=(lower P.guard (regs n q v) r).map (inner P n q v))
      big hq hv le (by intro w; rw [act_inner _ _ _ _ _ _ hq hv,if_pos ok])
    exact seg.link ih

def out (P : Program) (x : Tape n) (q v : Nat) :=
  let d := (ordinary P).jump x q v
  if d<P.cap n then border d else 2

theorem round {q v : Nat} (big : peak P n ≤ C n)
    (hq : q<P.cap n) (hv : v<P.branching n) :
    Segment (micro P C) x (inner P n q v 0) (out P x q v) ((ordinary P).reads n q v) := by
  let e := regs n q v
  let b := P.guard.eval x e
  have p := lower_correct P.guard x e rfl
  have body := from_path big hq hv p
  have quit := at_inner (x:=x) (op:=skip n (leave P e (finish b))) big hq hv p.last_le (by
    intro w
    rw [act_inner _ _ _ _ _ _ hq hv,if_neg (halt _)])
  have he : leave P e (finish b) = out P x q v := by
    simp only [leave, output]
    rfl
  rw [he] at quit
  have u := body.link quit
  simpa only [skip,Action.to,no_ask,List.append_nil] using u

#print axioms round
end Phase7B.Probe
