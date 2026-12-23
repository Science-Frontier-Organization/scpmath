import Rescale

/- The sentinel n selects no cache. Pre-read the actual bit i otherwise.
   It cannot be retroactively chosen by a transition. -/
namespace Phase7B.Probe
open Uniform

def scrub (i : Nat) {n} (t : List (Fin n)) := t.filter fun j => decide (j.val≠i)
def saved (i : Nat) {n} (t : List (Fin n)) := ask n i ++ scrub i t

variable {n : Nat}

theorem scrub_cat (i : Nat) (t r : List (Fin n)) :
    scrub i (t++r)=scrub i t++scrub i r := List.filter_append _ _

theorem scrub_skip (i : Fin n) (t : List (Fin n)) :
    scrub i.val t = skipBit i t := by
  unfold scrub skipBit outside
  congr 1
  funext j
  simp [Fin.ext_iff]

theorem saved_real (i : Fin n) (t : List (Fin n)) :
    saved i.val t = firstOnly i t := by
  simp [saved,ask,i.isLt,scrub_skip,firstOnly]

theorem saved_none (t : List (Fin n)) : saved n t=t := by
  have e : (fun i : Fin n => decide (i.val≠n)) = (fun _ => true) :=
    funext fun i => decide_eq_true (Nat.ne_of_lt i.isLt)
  simp only [saved,no_ask,List.nil_append,scrub,e]
  simp

theorem scrub_probe (n i j : Nat) :
    scrub i (ask n j) = ask n (if j=i then n else j) := by
  by_cases h : j=i
  · subst j
    by_cases hi : i<n <;> simp [scrub,ask,hi]
  · by_cases hj : j<n <;> simp [scrub,ask,h,hj]

theorem can_save (k : Nat) (t : List (Fin n)) (h : cost t ≤ k+1) :
    ∃ i, i≤n ∧ cost (saved i t) ≤ k := by
  by_cases a : cost t≤k
  · exact ⟨n,Nat.le_refl n,by rw [saved_none]; exact a⟩
  have ne : repeated t≠[] := by
    intro e
    apply a
    simp [cost,e]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  have le := save_bit i t hi
  exact ⟨i.val,Nat.le_of_lt i.isLt,by rw [saved_real]; omega⟩

def box (n i : Nat) (b : Bool) (q : Nat) :=
  if live q then frame n i b q else q

theorem box_one (n i b q) : box n i b q=1 ↔ q=1 := by
  unfold box
  split
  · next h => exact iff_of_false (frame_live ..).1 h.1
  · exact Iff.rfl

theorem box_live (n i b q) : live (box n i b q) ↔ live q := by
  unfold box
  split
  · next h => exact iff_of_true (frame_live ..) h
  · exact Iff.rfl

theorem box_zero (n i b) : box n i b 0=frame n i b 0 := if_pos init_live
theorem box_yes (n i b) : box n i b 1=1 := if_neg (by simp [live])

def ceiling (P : Program) (n : Nat) := loopBound P.cap n+1

theorem ceiling_poly (P : Program) : Poly (ceiling P) :=
  (loop_poly (show Poly P.cap from Poly.pow _)).add (Poly.konst 1)

theorem box_fits {q i} {P : Program} (hi : i≤n) (hq : q<P.cap n) (h : live q) (b : Bool) :
    box n i b q < ceiling P n := by
  rw [box,if_pos h]
  exact Nat.lt_succ_of_le (frame_le hi b (Nat.le_of_lt hq))

#print axioms can_save
end Phase7B.Probe
