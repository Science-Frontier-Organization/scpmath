import FirstBatch.VI.DetHierarchy

/-! # The deterministic finite candidate list on the rational linear scale. -/

namespace FirstBatch.VI.D
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Rates
open Phase6B.Boolean

variable {a b d : Nat} {f : Language}

def At (j d : Nat) := D (budget j d)

theorem jump_index (ad : a ≤ d) (hd : 0 < d) (lo : ¬At a d f) (hi : L f) :
    ∃ h, a ≤ h ∧ h < d ∧ ¬At h d f ∧ At (h+1) d f := by
  have step (i : Nat) (ai : a ≤ i) (u : At i d f) :
      ∃ h, a ≤ h ∧ h < i ∧ ¬At h d f ∧ At (h+1) d f := by
    induction ai with
    | refl => exact False.elim (lo u)
    | @step j l ih =>
      by_cases x : At j d f
      · obtain ⟨r,w,v,t⟩ := ih x
        exact ⟨r,w,Nat.lt_succ_of_lt v,t⟩
      · exact ⟨j,l,Nat.lt_succ_self _,x,u⟩
  have eq : budget d d = id := funext fun n => Nat.mul_div_cancel _ hd
  apply step d ad
  rwa [At,eq,D.full]

theorem proposition54 (lt : a < b) (bd : b ≤ d) (hi : L f) (lo : ¬At a d f) :
    ∃ h, a ≤ h ∧ h < d ∧ At b d (changed (shrink a h) f) ∧
      ¬At a d (changed (shrink a h) f) ∧ L (changed (shrink a h) f) ∧
      (AC f → AC (changed (shrink a h) f)) := by
  have hd : 0 < d := by omega
  obtain ⟨h,le,small,bad,good⟩ := jump_index (by omega : a ≤ d) hd lo hi
  have k := term_length (shrink_ok a h)
  have u : At b d (changed (shrink a h) f) :=
    mono (fun n => (first_rate a h n d hd).trans
      (quot (Nat.mul_le_mul_left n (show a+1 ≤ b from lt)) d hd)) _ (simulate k good)
  refine ⟨h,le,small,u,?_,in_L u,ac_prefix k (shrink_le le)⟩
  intro v
  have w := simulate (term_length (top_ok a h)) v
  rw [restored_all le] at w
  exact bad (eventually_mono ⟨a*a,fun n hn => quot (cost_top le n hn) d hd⟩ _ w)

theorem plateau (lt : a < b) (bd : b ≤ d) : At a d = At b d ↔ At a d = L := by
  constructor
  · intro e
    funext f
    apply propext
    refine ⟨in_L,fun hf => ?_⟩
    by_contra lo
    obtain ⟨_,_,_,l,r,_⟩ := proposition54 lt bd hf lo
    exact r (e.symm ▸ l)
  · intro e
    funext f
    exact propext ⟨mono (fun n => quot (Nat.mul_le_mul_left n lt.le) d (by omega)) f,
      fun u => e.symm ▸ in_L u⟩

theorem hard_list (lt : a < b) (bd : b ≤ d) (small : a*den ≤ d) :
    ∃ h, a ≤ h ∧ h < d ∧ At b d (changed (shrink a h) hard) ∧
      ¬At a d (changed (shrink a h) hard) ∧ L (changed (shrink a h) hard) ∧
      AC (changed (shrink a h) hard) := by
  have no : ¬At a d hard := fun h =>
    lower _ ⟨0,fun n _ => low small (by omega) n⟩ (subset h)
  obtain ⟨h,h₀,h₁,u,v,l,c⟩ := proposition54 lt bd Verifier.in_L no
  exact ⟨h,h₀,h₁,u,v,l,c (of_uniform I.hard_ac)⟩

#print axioms proposition54
#print axioms hard_list
end FirstBatch.VI.D
