import Expressible
import ProbeLoop

namespace Phase7B.Probe
open Uniform

variable {a b c : Env → Nat} {r : Env → Bool} {G H : Task}
theorem Num.active (u : Num a) : Pred (fun e => live (a e)) :=
  (u.eq (Num.k 1)).neg.meet (u.eq (Num.k 2)).neg
theorem Num.answer (u : Num a) : Bit (fun e => Probe.answer (a e)) :=
  (u.eq (Num.k 1)).dec
theorem Bit.finish (u : Bit r) : Num (fun e => Probe.finish (r e)) :=
  u.pick (Num.k 1) (Num.k 2)
theorem Num.lhs (u : Num a) : Num (fun e => Probe.lhs (a e)) :=
  (Num.k 3).add ((Num.k 3).mul u)
theorem Num.rhs (v : Bit r) (u : Num a) : Num (fun e => Probe.rhs (r e) (a e)) :=
  ((Num.k 4).add ((Num.k 3).mul u)).add v.toNat
theorem Num.frame (n : Num a) (i : Num b) (v : Bit r) (u : Num c) :
    Num (fun e => Probe.frame (a e) (b e) (r e) (c e)) :=
  ((Num.k 3).add ((Num.k 2).mul (((n.add (Num.k 1)).mul u).add i))).add v.toNat

theorem pair_fixed (op : Logic) (g : Fixed G) (h : Fixed H) : Fixed (couple op G H) := by
  intro f a hf u
  have rr := (u.sub (Num.k 3)).div (Num.k 3)
  have v := (u.sub (Num.k 3)).mod (Num.k 3)
  have b := (v.eq (Num.k 2)).dec
  have l := (g hf rr).map (enc:=fun _ => lhs) (fun z => z.lhs)
  have t := (h hf rr).map
    (enc:=fun e => rhs (decide ((a e-3)%3=2))) (fun z => Num.rhs b z)
  exact Inst.pick (u.lt (Num.k 3)) (Inst.skip hf.1 (Num.k (lhs 0)))
    (Inst.pick (v.eq (Num.k 0))
      (Inst.pick rr.active l (Inst.skip hf.1 (Num.rhs rr.answer (Num.k 0))))
      (Inst.pick rr.active t (Inst.skip hf.1 (Bit.logic op b rr.answer).finish)))

theorem loop_fixed (op : Logic) (z : Bool) (k : Term) (g : Fixed G) :
    Fixed (cycleTask op z k G) := by
  intro f a hf u
  have p := (u.sub (Num.k 3)).div (Num.k 2)
  have v := (((u.sub (Num.k 3)).mod (Num.k 2)).eq (Num.k 1)).dec
  have d := hf.1.add (Num.k 1)
  have i := p.mod d
  have r := p.div d
  have base := Inst.skip hf.1 (Num.frame hf.1 (Num.k 0) (Bit.k z) (Num.k 0))
  have sub := (g (hf.push i) r).map
    (enc:=fun e => frame (f e).length (((a e-3)/2)%((f e).length+1)) (decide ((a e-3)%2=1)))
    (fun w => Num.frame hf.1 i v w)
  have exit := Inst.skip hf.1 (Num.frame hf.1 (i.add (Num.k 1))
    (Bit.logic op v r.answer) (Num.k 0))
  exact Inst.pick (u.lt (Num.k 3)) base
    (Inst.pick (i.lt (hf.1.min (hf.eval k))) (Inst.pick r.active sub exit) (Inst.skip hf.1 v.finish))

def lower : Formula → Task
  | .literal b => fun e _ => skip e.length (finish b)
  | .lt a b => fun e _ => skip e.length (finish (decide (a.eval e < b.eval e)))
  | .read t => fun e _ => ⟨t.eval e,finish⟩
  | .both op a b => couple op (lower a) (lower b)
  | .fold op z k a => cycleTask op z k (lower a)

def bound : Formula → Nat → Nat
  | .literal _ | .lt _ _ | .read _ => fun _ => 2
  | .both _ a b => pairBound (bound a) (bound b)
  | .fold _ _ _ a => loopBound (bound a)

theorem lower_fixed (f : Formula) : Fixed (lower f) := by
  induction f with
  | literal b => exact fun hf _ => Inst.skip hf.1 (Num.k _)
  | lt a b => exact fun hf _ => Inst.skip hf.1 ((hf.eval a).lt (hf.eval b)).dec.finish
  | read t => exact fun hf _ => ⟨hf.eval t,fun _ => Num.k _⟩
  | both op _ _ a b => exact pair_fixed op a b
  | fold op z k _ a => exact loop_fixed op z k a

theorem bound_poly (f : Formula) : Poly (bound f) := by
  induction f with
  | literal | lt | read => exact Poly.konst _
  | both _ _ _ a b => exact pair_poly a b
  | fold _ _ _ _ a => exact loop_poly a

theorem lower_correct (f : Formula) : Correct f (lower f) (bound f) := by
  induction f with
  | literal b =>
    apply atomic
    intro n x e he
    exact ⟨rfl,by simp [lower,skip,he,Formula.queries]⟩
  | lt a b =>
    apply atomic
    intro n x e he
    exact ⟨rfl,by simp [lower,skip,he,Formula.queries]⟩
  | read t =>
    apply atomic
    intro n x e he
    exact ⟨rfl,rfl⟩
  | both op a b l r => exact couple_ok op _ _ l r
  | fold op z k a l => exact loop_ok op z k _ l

#print axioms lower_correct
#print axioms lower_fixed
#print axioms bound_poly
end Phase7B.Probe
