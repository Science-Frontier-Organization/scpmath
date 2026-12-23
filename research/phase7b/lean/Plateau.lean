import Hierarchy
import Allowance

/- An exact criterion for a plateau of rational rates. Even when a witness
   cannot be selected effectively from the rate pair, it belongs to a given
   finite list of explicitly rescaled copies of any hard language. -/
namespace Phase7B.Rates
open Uniform Probe

theorem top_ok (a h : Nat) : Length (top a h) :=
  (((len.mul (Num.k (h+1))).add (Num.k a)).div (Num.k (a+1)))

theorem restored_all {a h} (ha : a≤h) (f : Language) :
    changed (top a h) (changed (shrink a h) f) = f := by
  funext n x
  exact propext (double_eq _ _ _ _ (inverse ha n).1 (inverse ha n).2)

theorem one_step {a b d h} (lt : a<b) (hd : 0<d) (ha : a≤h) (f : Language) :
    (At (h+1) d f → At b d (changed (shrink a h) f)) ∧
    (At a d (changed (shrink a h) f) → At h d f) := by
  constructor
  · intro f₁
    exact monotone (show a+1≤b from lt) hd _ (limited_mono _ _
      (fun n => first_rate a h n d hd) _ (scale_limit (shrink_ok a h) f₁))
  · intro f₀
    have u := scale_limit (top_ok a h) f₀
    rw [restored_all ha] at u
    exact eventually_mono ⟨a*a,fun n hn => quot (cost_top ha n hn) _ hd⟩ _ u

theorem jump_index {a d} (ad : a≤d) (hd : 0<d) {f : Language}
    (lo : ¬At a d f) (hi : NL f) : ∃ h, a≤h ∧ h<d ∧ ¬At h d f ∧ At (h+1) d f := by
  have step (i : Nat) (ai : a≤i) (u : At i d f) :
      ∃ h, a≤h ∧ h<i ∧ ¬At h d f ∧ At (h+1) d f := by
    induction ai with
    | refl => exact False.elim (lo u)
    | @step j l ih =>
      by_cases x : At j d f
      · obtain ⟨r,w,v,t⟩ := ih x
        exact ⟨r,w,Nat.lt_succ_of_lt v,t⟩
      · exact ⟨j,l,Nat.lt_succ_self _,x,u⟩
  have eq : budget d d = (fun n => n) := funext fun n => Nat.mul_div_cancel _ hd
  apply step _ ad
  rw [At,eq]
  exact full _ hi

theorem list_witness {a b d : Nat} (lt : a<b) (bd : b≤d)
    {f : Language} (hi : NL f) (lo : ¬At a d f) :
    ∃ h, a≤h ∧ h<d ∧ At b d (changed (shrink a h) f) ∧ ¬At a d (changed (shrink a h) f) := by
  have hd : 0<d := by omega
  obtain ⟨h,u,v,bad,good⟩ := jump_index (by omega : a≤d) hd lo hi
  have j := one_step lt hd u f
  exact ⟨h,u,v,j.1 good,mt j.2 bad⟩

theorem plateau {a b d : Nat} (lt : a<b) (bd : b≤d) :
    At a d = At b d ↔ At a d = NL := by
  have h := monotone (Nat.le_of_lt lt) (show 0<d by omega)
  constructor
  · intro e
    funext f
    apply propext
    refine ⟨subset_NL _,?_⟩
    intro v
    apply Classical.byContradiction
    intro no
    obtain ⟨j,_,_,l,r⟩ := list_witness lt bd v no
    exact r (e.symm ▸ l)
  · intro e
    funext f
    exact propext ⟨h f,fun u => e.symm ▸ subset_NL _ u⟩

theorem L_plateau {a b d : Nat} (lt : a<b) (bd : b≤d) :
    Collapse a b d ↔ Sub L (At a d) := by
  constructor
  · intro c f v
    apply Classical.byContradiction
    intro no
    obtain ⟨j,_,_,l,r⟩ := list_witness lt bd (subset_L v) no
    exact r (c _ (scale_L (shrink_ok a j) v) l)
  · exact fun h f u _ => h f u

theorem examples {a b d : Nat} (lt : a<b) (bd : b≤d) (ha : a*den≤d) :
    ∃ h, a≤h ∧ h<d ∧ L (changed (shrink a h) hard) ∧
      At b d (changed (shrink a h) hard) ∧ ¬At a d (changed (shrink a h) hard) := by
  have bad : ¬At a d hard := lower _ ⟨0,fun n _ => low ha (by omega) n⟩
  obtain ⟨j,u,v,x,y⟩ := list_witness lt bd (subset_L Verifier.in_L) bad
  exact ⟨j,u,v,scale_L (shrink_ok a j) Verifier.in_L,x,y⟩

#print axioms plateau
#print axioms L_plateau
#print axioms examples
end Phase7B.Rates
