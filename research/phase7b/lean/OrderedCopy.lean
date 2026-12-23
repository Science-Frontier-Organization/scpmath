import CopyWalk

namespace Phase7B.Copy
open Uniform Probe Order

variable {P : Program} {a : Term} {C : Nat → Nat} {n m q i k v : Nat}

theorem prepend {j} {r : List (Fin m)} (hi : Increasing r)
    (prev : ∀ z∈r, (n+2)*(i+1)≤z.val) :
    let t := ask m (addr m n i j) ++ r
    Increasing t ∧ ∀ z∈t, (n+2)*i ≤ z.val := by
  have start : ∀ z∈r, (n+2)*i≤z.val := by
    intro z hz
    have a := prev z hz
    rw [Nat.mul_succ] at a
    omega
  dsimp
  by_cases h : j<n
  · rw [addr,if_pos h,ask]
    split
    · rw [List.singleton_append]
      constructor
      · refine List.pairwise_cons.mpr ⟨?_,hi⟩
        intro z hz
        have a := prev z hz
        rw [Nat.mul_succ] at a
        simp
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|b
        · exact Nat.le_add_right ..
        · exact start z b
    · exact ⟨hi,start⟩
  · rw [addr,if_neg h,no_ask]
    exact ⟨hi,start⟩

theorem ordered {y : Tape (size P n)} {t} (le : i≤P.cap n)
    (p : Goes (R P a C) y k (loc (size P n) n i q) t) :
    Increasing t ∧ ∀ z∈t, (n+2)*i≤z.val := by
  induction k generalizing i q t with
  | zero =>
    generalize e : loc (size P n) n i q=j at p
    cases p
    simp [Increasing]
  | succ k ih =>
    cases p with
    | @go _ _ w r _ l _ z =>
      have liveQ := (loc_live ..).mp l
      obtain ⟨hi,hq,hv⟩ := valid le liveQ z
      have h := step (a:=a) (C:=C) (y:=y) liveQ hi hq hv
      rw [h.2] at z
      rw [h.1]
      obtain ⟨u,v⟩ := ih hi z
      exact prepend u v

theorem every {y : Tape m} {t} (p : Has (R P a C) y 0 t) : Increasing t := by
  obtain ⟨k,g⟩ := p
  cases g with
  | @go k _ v r _ _ _ h =>
    have eq : size P v=m := by
      apply Classical.byContradiction
      intro no
      apply h.not_two
      rw [first_jump,if_neg no]
    subst m
    rw [first_jump,if_pos rfl] at h
    rw [first_empty,List.nil_append]
    exact (ordered (Nat.zero_le _) h).1

theorem projected (hc : ∀ m, stopBound m ≤ C m) (g : P.guard=.read a) (x : Tape n) :
    (∃ t, Has (R P a C) (replicate P x) 0 t) ↔ P.language n x := by
  constructor
  · rintro ⟨t,k,v⟩
    cases v with
    | @go j _ w r _ _ _ z =>
      have e : size P w=size P n := by
        apply Classical.byContradiction
        intro no
        apply z.not_two
        rw [first_jump,if_neg no]
      have l := unique P e
      subst w
      rw [first_jump,if_pos rfl] at z
      obtain ⟨s,b⟩ := backward g (Nat.zero_le _) z
      exact ⟨s,(counted P x s).mpr ⟨_,b⟩⟩
  · intro h
    obtain ⟨j,r,lt,p⟩ := accepts_short P x h
    obtain ⟨t,z⟩ := forward (hc _) g p (by simpa using Nat.le_of_lt lt : 0+j ≤ P.cap n)
    have init : 0 < C (size P n) := Nat.lt_of_lt_of_le
      (by unfold stopBound; omega) (hc _)
    have u : n < (size P n+2)^(P.guesses+1) := by
      have b := Nat.pow_le_pow_right (show 0<size P n+2 by omega)
        (show 1≤P.guesses+1 by omega)
      rw [Nat.pow_one] at b
      have := (room P n).2
      omega
    have w : Goes (R P a C) (replicate P x) j
        ((R P a C).jump (replicate P x) 0 n) t := by
      rw [first_jump,if_pos rfl]
      exact z
    exact ⟨_,_,Goes.go init init_live u w⟩

#print axioms every
#print axioms projected
end Phase7B.Copy
