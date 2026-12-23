import Packed

namespace Phase7B.Probe
open Uniform

variable {a b c d r : Env → Nat} {f : Env → Env} {p q : Env → Prop}

theorem Pred.equiv (h : Pred p) (e : ∀ s, p s ↔ q s) : Pred q :=
  (funext fun s => propext (e s) : p=q) ▸ h

theorem Num.outer (x : Num a) : Num (fun s => border (a s)) :=
  (x.lt (Num.k 3)).pick x ((Num.k 2).mul x)
theorem Num.outside (x : Num a) : Pred (fun s => isBorder (a s)) := by
  have y := (((x.sub (Num.k 3)).mod (Num.k 2)).eq (Num.k 1))
  exact ((x.lt (Num.k 3)).neg.meet y.neg).neg.equiv (by intro; unfold isBorder; omega)
theorem Num.back (x : Num a) : Num (fun s => original (a s)) :=
  (x.lt (Num.k 3)).pick x (x.div (Num.k 2))
theorem Num.pack (m : Num a) (n : Num b) (x : Num c) (y : Num d) (z : Num r) :
    Num (fun s => Probe.pack (a s) (b s) (c s) (d s) (r s)) :=
  (Num.k 3).add ((Num.k 2).mul ((m.mul ((n.mul z).add y)).add x))
theorem Well.regs (x : Num a) (y : Num b) (z : Num c) :
    Well (fun s => Probe.regs (a s) (b s) (c s)) := ⟨x,y,z,fun _ => Num.k 0⟩
theorem Num.cap (P : Program) (x : Num a) :
    Num (fun s => P.cap (a s)) := (x.add (Num.k 2)).pow (P.power+2)
theorem Num.branching (P : Program) (x : Num a) :
    Num (fun s => P.branching (a s)) := (x.add (Num.k 2)).pow P.guesses

theorem leave_fixed (P : Program) (hf : Well f) (u : Num r) :
    Num (fun s => leave P (f s) (r s)) := by
  have a : Num (fun s => (if answer (r s) then P.yes else P.no).eval (f s)) := by
    have el := u.answer.pick (hf.eval P.yes) (hf.eval P.no)
    have e : (fun s => (if answer (r s) then P.yes else P.no).eval (f s)) =
        (fun s => if answer (r s) then P.yes.eval (f s) else P.no.eval (f s)) :=
      funext fun s => by cases answer (r s) <;> rfl
    rw [e]
    exact el
  exact (a.lt (Num.cap P hf.1)).pick a.outer (Num.k 2)

theorem act_fixed (P : Program) : Inst (act P) := by
  have m := Num.cap P len
  have n := Num.branching P len
  have k := (state.sub (Num.k 3)).div (Num.k 2)
  have p := k.mod m
  have v := (k.div m).mod n
  have r := (k.div m).div n
  have hf := Well.regs len p v
  have g := lower_fixed P.guard hf r
  have method := g.map (enc:=fun s => pack (P.cap s.length) (P.branching s.length)
    (((s.here-3)/2)%(P.cap s.length))
    ((((s.here-3)/2)/(P.cap s.length))%(P.branching s.length)))
    (fun u => Num.pack m n p v u)
  exact Inst.pick state.outside (Inst.skip len (Num.pack m n state.back guess (Num.k 0)))
    (Inst.pick r.active method (Inst.skip len (leave_fixed P hf r)))

#print axioms act_fixed
end Phase7B.Probe
