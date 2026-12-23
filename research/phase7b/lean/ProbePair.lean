import ProbePath

namespace Phase7B.Probe
open Uniform

def lhs (r : Nat) := 3 + 3*r
def rhs (v : Bool) (r : Nat) := 4 + 3*r + v.toNat

def couple (op : Logic) (G H : Task) : Task := fun e j =>
  if j<3 then skip e.length (lhs 0) else
  let r := (j-3)/3
  if (j-3)%3 = 0 then
    if live r then (G e r).map lhs else skip e.length (rhs (answer r) 0)
  else
    let a := decide ((j-3)%3=2)
    if live r then (H e r).map (rhs a) else skip e.length (finish (op a (answer r)))

variable (op : Logic) (G H : Task) (e : Env)

theorem lhs_step (r : Nat) :
    couple op G H e (lhs r) =
      if live r then (G e r).map lhs else skip e.length (rhs (answer r) 0) := by
  have h : ¬lhs r<3 := by unfold lhs; omega
  have a : (lhs r-3)/3=r := by unfold lhs; omega
  have b : (lhs r-3)%3=0 := by unfold lhs; omega
  simp only [couple,if_neg h,a,b,if_true]

theorem rhs_step (v : Bool) (r : Nat) :
    couple op G H e (rhs v r) =
      if live r then (H e r).map (rhs v) else skip e.length (finish (op v (answer r))) := by
  have h : ¬rhs v r<3 := by unfold rhs; omega
  have a : (rhs v r-3)/3=r := by cases v <;> simp [rhs] <;> omega
  have b : (rhs v r-3)%3≠0 := by cases v <;> simp [rhs] <;> omega
  have k : decide ((rhs v r-3)%3=2)=v := by cases v <;> simp [rhs] <;> omega
  simp only [couple,if_neg h,a,if_neg b,k]

def pairBound (A B : Nat → Nat) (n : Nat) := 5+3*(A n+B n)

theorem pair_poly {A B} (a : Poly A) (b : Poly B) : Poly (pairBound A B) :=
  (Poly.konst _).add ((Poly.konst 3).mul (a.add b))

theorem couple_ok {a b : Formula} {A B} (l : Correct a G A) (r : Correct b H B) :
    Correct (.both op a b) (couple op G H) (pairBound A B) := by
  intro n x v hv
  let bound := pairBound A B n
  let U := couple op G H v
  have ll (j) : live (lhs j) := later (by unfold lhs; omega)
  have lr (c j) : live (rhs c j) := later (by unfold rhs; omega)
  have bl (j) (h : j≤A n) : lhs j≤bound := by unfold lhs bound pairBound; omega
  have br (c j) (h : j≤B n) : rhs c j≤bound := by
    cases c <;> simp [rhs,bound,pairBound] <;> omega
  have leftRun := (l x v hv).lift (g:=U) lhs bl (fun j _ hj =>
    ⟨ll j,by unfold U; rw [lhs_step,if_pos hj]⟩)
  let va := a.eval x v
  let vb := b.eval x v
  have rightRun := (r x v hv).lift (g:=U) (rhs va) (br va) (fun j _ hj =>
    ⟨lr va j,by unfold U; rw [rhs_step,if_pos hj]⟩)
  have endR : Path x U bound (rhs va (finish vb)) (finish (op va vb)) [] := by
    apply Path.jump (b:=finish (op va vb)) rightRun.last_le (lr _ _)
    · unfold U
      rw [rhs_step,if_neg (halt _),output,hv]
    · exact .stop (Nat.le_trans (short _) (by unfold bound pairBound; omega))
  have endL : Path x U bound (lhs (finish va)) (rhs va 0) [] := by
    apply Path.jump (b:=rhs va 0) leftRun.last_le (ll _)
    · unfold U
      rw [lhs_step,if_neg (halt _),output,hv]
    · exact .stop (br _ _ (Nat.zero_le _))
  have p := (leftRun.link endL).link (rightRun.link endR)
  rw [List.append_nil,List.append_nil] at p
  exact Path.jump (b:=lhs 0) (Nat.zero_le _) init_live (by simp [couple,hv]) p

#print axioms couple_ok
end Phase7B.Probe
