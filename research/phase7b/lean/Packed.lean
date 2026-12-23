import Counted

namespace Phase7B.Probe
open Uniform

def border (q : Nat) := if q<3 then q else 2*q
def isBorder (p : Nat) := p<3 ∨ (p-3)%2=1
instance (p : Nat) : Decidable (isBorder p) := by unfold isBorder; infer_instance
def original (p : Nat) := if p<3 then p else p/2
def pack (c d q v r : Nat) := 3+2*(c*(d*r+v)+q)
def inner (P : Program) (n : Nat) := pack (P.cap n) (P.branching n)

theorem border_live (q : Nat) : live (border q) ↔ live q := by
  unfold border live
  split <;> omega
theorem border_one (q : Nat) : border q=1 ↔ q=1 := by unfold border; split <;> omega
theorem border_ok (q : Nat) : isBorder (border q) := by
  unfold isBorder border
  split <;> omega
theorem border_back (q : Nat) : original (border q)=q := by
  unfold original border
  split <;> (try split) <;> omega
theorem pack_live (c d q v r) : live (pack c d q v r) := later (by unfold pack; omega)
theorem pack_ne (c d q v r) : ¬isBorder (pack c d q v r) := by
  unfold isBorder pack
  omega

def leave (P : Program) (e : Env) (r : Nat) : Nat :=
  let u := (if answer r then P.yes else P.no).eval e
  if u < P.cap e.length then border u else 2

def act (P : Program) : Env → Action := fun e =>
  let n := e.length
  let p := e.here
  let c := P.cap n
  let d := P.branching n
  if isBorder p then skip n (pack c d (original p) e.choice 0) else
  let a := (p-3)/2
  let q := a%c
  let v := (a/c)%d
  let r := (a/c)/d
  if live r then (lower P.guard (regs n q v) r).map (pack c d q v)
  else skip n (leave P (regs n q v) r)

theorem act_border (P : Program) (n q v : Nat) :
    act P (regs n (border q) v)=skip n (inner P n q v 0) := by
  simp only [act,regs,border_ok,if_true,border_back,inner]

theorem act_inner (P : Program) (n q v r w : Nat) (hq : q<P.cap n) (hv : v<P.branching n) :
    act P (regs n (inner P n q v r) w) =
      if live r then (lower P.guard (regs n q v) r).map (inner P n q v)
      else skip n (leave P (regs n q v) r) := by
  have a : (inner P n q v r - 3)/2 = P.cap n*(P.branching n*r+v)+q := by
    unfold inner pack; omega
  have c : 0 < P.cap n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have d : 0 < P.branching n := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  have no : ¬isBorder (inner P n q v r) := pack_ne _ _ _ _ _
  simp only [act,regs,if_neg no,a,Nat.mul_add_div c,Nat.div_eq_of_lt hq,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hq,Nat.mul_add_div d,Nat.div_eq_of_lt hv,Nat.mod_eq_of_lt hv]
  rfl

def peak (P : Program) (n : Nat) := inner P n (P.cap n) (P.branching n) (bound P.guard n) + 1

theorem peak_poly (P : Program) : Poly (peak P) := by
  have c : Poly P.cap := Poly.pow _
  have d : Poly P.branching := Poly.pow _
  have z := (c.mul ((d.mul (bound_poly P.guard)).add d)).add c
  exact ((Poly.konst 3).add ((Poly.konst 2).mul z)).add (Poly.konst 1)

theorem has_room (P : Program) : ∃ u : Nat, ∀ n, peak P n ≤ (n+2)^(u+2) := by
  obtain ⟨u,h⟩ := peak_poly P
  exact ⟨u, fun n => Nat.le_trans (h n)
    (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem border_fits {P : Program} {n q} (hq : q<P.cap n) : border q < peak P n := by
  unfold border peak inner pack
  split <;> omega

theorem packed_fits {P : Program} {n q v r} (hq : q<P.cap n)
    (hv : v<P.branching n) (hr : r≤bound P.guard n) : inner P n q v r < peak P n := by
  have a := Nat.add_le_add (Nat.mul_le_mul_left (P.branching n) hr) (Nat.le_of_lt hv)
  have b := Nat.mul_le_mul_left (P.cap n) a
  unfold peak inner pack
  omega

#print axioms packed_fits
#print axioms act_inner
end Phase7B.Probe
