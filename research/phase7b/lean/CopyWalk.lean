import CopyCode

namespace Phase7B.Copy
open Uniform Probe Order

def R (P : Program) (a : Term) (C : Nat → Nat) :=
  flat C (fun m => (m+2)^(P.guesses+1)) (run P a)

variable {P : Program} {a : Term} {C : Nat → Nat} {n m q i k v : Nat}
variable {x : Tape n} {y : Tape (size P n)} {t : List (Fin (size P n))}

theorem first_jump (P : Program) (a : Term) (C : Nat → Nat) (y : Tape m) (v : Nat) :
    (R P a C).jump y 0 v=if size P v=m then loc m v 0 0 else 2 := by
  simp only [R,flat,begin_ok,beginAt,skip,Action.to]
theorem first_empty (P : Program) (a : Term) (C : Nat → Nat) (m v : Nat) :
    (R P a C).reads m 0 v=[] := by simp only [R,flat,begin_ok,beginAt,skip,no_ask]

theorem valid (hi : i≤P.cap n) (l : live q)
    (p : Goes (R P a C) y k ((R P a C).jump y (loc (size P n) n i q) v) t) :
    i<P.cap n ∧ q<P.cap n ∧ v<P.branching n := by
  apply Classical.byContradiction
  intro no
  apply p.not_two
  simp only [R,flat,step_ok a hi l,tick,if_neg no,skip,Action.to]

theorem step (l : live q) (hi : i<P.cap n) (hq : q<P.cap n) (hv : v<P.branching n) :
    let p := loc (size P n) n i q
    let e := regs n q v
    let j := addr (size P n) n i (a.eval e)
    (R P a C).reads (size P n) p v=ask (size P n) j ∧
    (R P a C).jump y p v=loc (size P n) n (i+1)
      ((if bits y j then P.yes else P.no).eval e) := by
  simp only [R,flat,step_ok a (Nat.le_of_lt hi) l,tick,hi,hq,hv,true_and,if_true,
    Action.to,and_self]

theorem jump (g : P.guard=.read a) (l : live q)
    (hi : i<P.cap n) (hq : q<P.cap n) (hv : v<P.branching n) :
    (R P a C).jump (replicate P x) (loc (size P n) n i q) v =
       loc (size P n) n (i+1) ((ordinary P).jump x q v) := by
  rw [(step (a:=a) (y:=replicate P x) (C:=C) l hi hq hv).2,bit _ _ hi]
  simp only [ordinary,g,Formula.eval]

theorem forward {r} (hc : stopBound (size P n) ≤ C (size P n)) (g : P.guard=.read a)
    (z : Goes (ordinary P) x k q r) (le : i+k≤P.cap n) :
    ∃ t, Goes (R P a C) (replicate P x) k (loc (size P n) n i q) t := by
  induction z generalizing i with
  | done =>
    rw [loc_yes]
    exact ⟨_,.done⟩
  | @go j s w t hq l hv _ ih =>
    have hi : i < P.cap n := by omega
    obtain ⟨r,b⟩ := ih (i:=i+1) (by omega)
    have hs := Nat.lt_of_lt_of_le (loc_fits (room P n).2
      (Nat.le_trans (Nat.le_of_lt hi) (room P n).1)
      (Nat.le_trans (Nat.le_of_lt hq) (room P n).1)) hc
    have h : w < (size P n+2)^(P.guesses+1) := by
      have u := Nat.pow_le_pow_left (Nat.add_le_add_right (room P n).2 2) P.guesses
      exact Nat.lt_of_lt_of_le hv (Nat.le_trans u (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [← jump (C:=C) g l hi hq hv] at b
    exact ⟨_,Goes.go (v:=w) hs ((loc_live ..).mpr l) h b⟩

theorem backward (g : P.guard=.read a) (le : i≤P.cap n)
    (z : Goes (R P a C) (replicate P x) k (loc (size P n) n i q) t) :
    ∃ r, Goes (ordinary P) x k q r := by
  induction k generalizing t i q with
  | zero =>
    generalize h : loc (size P n) n i q=s at z
    cases z
    rw [(loc_one ..).mp h]
    exact ⟨_,.done⟩
  | succ k ih =>
    cases z with
    | @go _ _ v r _ l _ h =>
      have liveQ := (loc_live ..).mp l
      obtain ⟨hi,hq,hv⟩ := valid le liveQ h
      rw [jump g liveQ hi hq hv] at h
      obtain ⟨s,w⟩ := ih hi h
      exact ⟨_,Goes.go (v:=v) hq liveQ hv w⟩

#print axioms forward
#print axioms backward
end Phase7B.Copy
