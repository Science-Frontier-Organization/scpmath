import Rescale

/- Exact integer rates. Changing the finite initial segment avoids assuming
   any closure of the model under finite variants. -/
namespace Phase7B.Rates
open Probe Uniform

def budget (j d n : Nat) := n*j/d
def At (j d : Nat) := Limited (budget j d)
def shrink (a h n : Nat) := n*(a+1)/(h+1)
def top (a h n : Nat) := (n*(h+1)+a)/(a+1)
def expand (a h n : Nat) := if n<a*a then 0 else top a h n
def cut (a n : Nat) := if n<a*a then 0 else n

theorem shrink_ok (a h) : Length (shrink a h) :=
  (len.mul (Num.k (a+1))).div (Num.k (h+1))
theorem expand_ok (a h) : Length (expand a h) :=
  (len.lt (Num.k (a*a))).pick (Num.k 0)
    (((len.mul (Num.k (h+1))).add (Num.k a)).div (Num.k (a+1)))
theorem cut_ok (a) : Length (cut a) :=
  (len.lt (Num.k (a*a))).pick (Num.k 0) len

theorem quot {m n} (h : m≤n) (d : Nat) (hd : 0<d) : m/d ≤ n/d :=
  (Nat.le_div_iff_mul_le hd).mpr (Nat.le_trans (Nat.div_mul_le_self ..) h)

theorem monotone {a b d} (h : a≤b) (hd : 0<d) : Sub (At a d) (At b d) :=
  limited_mono _ _ fun n => quot (Nat.mul_le_mul_left n h) d hd

theorem first_rate (a h n d) (hd : 0<d) :
    budget (h+1) d (shrink a h n) ≤ budget (a+1) d n :=
  quot (Nat.div_mul_le_self ..) d hd

theorem sandwich (a h n) :
    n*(h+1) ≤ top a h n*(a+1) ∧ top a h n*(a+1) ≤ n*(h+1)+a := by
  have e : n*(h+1)+a < (top a h n+1)*(a+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at e
  exact ⟨by omega,Nat.div_mul_le_self ..⟩

theorem inverse {a h : Nat} (ha : a≤h) (n : Nat) :
    shrink a h (top a h n)=n ∧ n≤top a h n := by
  obtain ⟨u,v⟩ := sandwich a h n
  constructor
  · apply Nat.le_antisymm
    · apply (Nat.div_le_iff_le_mul (show 0 < h+1 by omega)).mpr
      omega
    · exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr u
  · exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left n (Nat.succ_le_succ ha)) u) (Nat.succ_pos _)

theorem cost_top {a h : Nat} (ha : a≤h) (n : Nat) (big : a*a≤n) :
    top a h n*a ≤ n*h := by
  rcases Nat.eq_or_lt_of_le ha with rfl | lt
  · have e : top a a n=n := by
      have t := (inverse (Nat.le_refl a) n).1
      rwa [shrink,Nat.mul_div_cancel _ (Nat.succ_pos _)] at t
    exact Nat.le_of_eq (congrArg (fun z => z*a) e)
  apply Nat.le_of_mul_le_mul_right _ (show 0<a+1 by omega)
  calc
    _ = top a h n*(a+1)*a := by ac_rfl
    _ ≤ (n*(h+1)+a)*a := Nat.mul_le_mul_right _ (sandwich a h n).2
    _ = n*h*a+(n*a+a*a) := by rw [Nat.add_mul,Nat.mul_succ,Nat.add_mul,Nat.add_assoc]
    _ ≤ n*h*a+n*(a+1) := by rw [Nat.mul_succ]; exact Nat.add_le_add_left (Nat.add_le_add_left big _) _
    _ ≤ n*h*a+n*h := Nat.add_le_add_left (Nat.mul_le_mul_left n lt) _
    _ = n*h*(a+1) := (Nat.mul_succ ..).symm

theorem second_rate {a h : Nat} (ha : a≤h) (n d) (hd : 0<d) :
    budget a d (expand a h n) ≤ budget h d n := by
  unfold expand
  split
  · simp [budget]
  · next e => exact quot (cost_top ha n (Nat.le_of_not_lt e)) d hd

theorem low {a d} (ha : a*den ≤ d) (hd : 0<d) (n : Nat) : budget a d n ≤ quota n := by
  apply (Nat.le_div_iff_mul_le den_pos).mpr
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = (n*a/d*d)*den := by unfold budget; ac_rfl
    _ ≤ (n*a)*den := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = n*(a*den) := Nat.mul_assoc ..
    _ ≤ n*d := Nat.mul_le_mul_left _ ha

#print axioms inverse
#print axioms second_rate
#print axioms low
end Phase7B.Rates
