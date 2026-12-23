import Ordered
import Reachability
import PackedSyntax

namespace Phase7B.Copy
open Uniform Probe Order

def size (P : Program) (n : Nat) := P.cap n*(n+2)
def replicate (P : Program) {n} (x : Tape n) : Tape (size P n) :=
  fun j => bits x (j.val%(n+2))

variable {P : Program} {n m : Nat}

theorem power (P : Program) (n) : size P n=(n+2)^(P.power+3) := (Nat.pow_succ ..).symm
theorem unique (P : Program) (h : size P n=size P m) : n=m := by
  rw [power,power] at h
  rcases Nat.lt_trichotomy n m with l|e|r
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_left (show n+2<m+2 by omega)
      (show P.power+3≠0 by omega))) h)
  · exact e
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_left (show m+2<n+2 by omega)
      (show P.power+3≠0 by omega))) h.symm)

theorem room (P : Program) (n) : P.cap n ≤ size P n ∧ n≤size P n := by
  have p := P.room n
  exact ⟨Nat.le_mul_of_pos_right _ (by omega : 0<n+2),
    Nat.le_trans (by omega : n≤n+2) (Nat.le_mul_of_pos_left _ (by omega : 0<P.cap n))⟩

def addr (m n t i : Nat) := if i<n then (n+2)*t+i else m

theorem slot (P : Program) {t i : Nat} (ht : t<P.cap n) (hi : i<n) :
    (n+2)*t+i < size P n := by
  have w := Nat.mul_le_mul_left (n+2) ht
  rw [Nat.mul_succ] at w
  rw [size,Nat.mul_comm (P.cap n)]
  omega

theorem bit (P : Program) (x : Tape n) {t : Nat} (ht : t<P.cap n) (i : Nat) :
    bits (replicate P x) (addr (size P n) n t i) = bits x i := by
  by_cases h : i<n
  · have a := slot P ht h
    have b : (n+2)*t+i < size P n := a
    rw [addr,if_pos h,bits,dif_pos b]
    simp only [replicate,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : i<n+2)]
  · rw [addr,if_neg h,no_bit,bits,dif_neg h]

theorem short {x : Tape n} (P : Program) (i : Nat) (q : P.Q n) (v : P.bit x i q=true) :
    ∃ k r, k<i ∧ Goes (ordinary P) x k q.val r := by
  induction i generalizing q with
  | zero => simp [P.zero] at v
  | succ i ih =>
    rcases (P.successor ..).mp v with rfl | ⟨w,b,h⟩
    · exact ⟨0,[],Nat.succ_pos _,.done⟩
    · obtain ⟨k,r,l,g⟩ := ih _ h
      let d := (ordinary P).jump x q.val b.val
      let dest := P.next n q b (P.guard.eval x (P.env n q b))
      have he : dest.val=d := by
        change (if h : d < P.cap n then (⟨d,h⟩ : P.Q n) else P.noState n).val=d
        split
        · rfl
        · next e =>
          have ne := g.not_two
          apply False.elim
          apply ne
          change (if h : d < P.cap n then (⟨d,h⟩ : P.Q n) else P.noState n).val=2
          rw [dif_neg e]
          rfl
      change Goes _ _ _ dest.val _ at g
      rw [he] at g
      exact ⟨k+1,_,Nat.succ_lt_succ l,Goes.go (v:=b.val) q.isLt w b.isLt g⟩

theorem accepts_short (P : Program) (x : Tape n) (h : P.language n x) :
    ∃ k r, k<P.cap n ∧ Goes (ordinary P) x k 0 r := by
  obtain ⟨t,g⟩ := (Success.language P x).mp h
  have v := P.complete_bit x ((P.exact_trace x (P.start n) t).mp g)
  exact short P _ _ v

#print axioms accepts_short
end Phase7B.Copy
