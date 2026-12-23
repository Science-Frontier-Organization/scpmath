import BudgetRates

namespace Phase7B.Rates
open Probe Uniform Phase6B.Boolean Phase6B.Segments Phase6B.Eight

theorem eventual_exclusion {k : Nat → Nat} {f : Language}
    (small : ∀ n, k n≤quota n)
    (late : ∃ N, ∀ n, N≤n → f n=hard n) : ¬ Limited k f := by
  rintro ⟨P,l,rfl⟩
  obtain ⟨b,poly,good⟩ := P.family.compile _ l
  obtain ⟨u,du,le⟩ := eventual b poly
  obtain ⟨v,w⟩ := late
  let n := u+v
  have hn : den≤n := by unfold n; omega
  obtain ⟨Q,G,qs,pool,size,ok,cc⟩ := good n
  have e : P.family.language n=hard n := w n (by unfold n; omega)
  rw [e] at ok cc
  have full : ∀ x, hard n x → Cheap G (quota n) x := by
    intro x hx
    obtain ⟨t,r,c⟩ := cc x hx
    exact ⟨t,r,Nat.le_trans c (small n)⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_right size _)
    (le n (by unfold n; omega))) (binary_lower hn G ok qs pool full)

def H (a : Nat) := changed (cut a) hard
theorem agree (a : Nat) (n) (h : a*a≤n) : H a n=hard n := by
  funext x
  rw [H,changed,cut,if_neg (Nat.not_lt.mpr h),window_eq]

theorem restored {a h} (ha : a≤h) :
    changed (expand a h) (changed (shrink a h) (H a)) = H a := by
  funext n x
  by_cases lt : n<a*a
  · have k : shrink a h 0=0 := by simp [shrink]
    have t : cut a 0=0 := by unfold cut; split <;> rfl
    have r : cut a n=0 := if_pos lt
    have l : expand a h n=0 := if_pos lt
    unfold H changed
    rw [l,k,t,r]
    have empty (x y : Tape 0) : x=y := funext fun i => Fin.elim0 i
    exact congrArg (hard 0) (empty _ _)
  · have l : expand a h n = top a h n := if_neg lt
    obtain ⟨e,b⟩ := inverse ha n
    exact propext (double_eq _ _ _ _ (l.symm ▸ e) (l.symm ▸ b))

def Collapse (a b d : Nat) := ∀ f, L f → At b d f → At a d f

theorem descend {a b d h} (lt : a<b) (hd : 0<d) (ha : a≤h) (same : Collapse a b d)
    (upper : At (h+1) d (H a)) : At h d (H a) := by
  have s₀ := scale_limit (shrink_ok a h) upper
  have s₁ : At (a+1) d (changed (shrink a h) (H a)) :=
    limited_mono _ _ (fun n => first_rate a h n d hd) _ s₀
  have sl := scale_L (shrink_ok a h) (scale_L (cut_ok a) Verifier.in_L)
  have s₂ := same _ sl (monotone (show a+1≤b from lt) hd _ s₁)
  have s₃ := scale_limit (expand_ok a h) s₂
  have back := restored ha
  unfold H at back
  rw [back] at s₃
  exact limited_mono _ _ (fun n => second_rate ha n d hd) _ s₃

theorem strict_witness {a b d : Nat} (lt : a<b) (bd : b≤d) (ha : a*den≤d) :
    ∃ f, L f ∧ At b d f ∧ ¬At a d f := by
  have hd : 0<d := by omega
  apply Classical.byContradiction
  intro no
  have same : Collapse a b d := fun f x y => Classical.byContradiction fun z => no ⟨f,x,y,z⟩
  have descent (h : Nat) (hge : a≤h) (ok : At h d (H a)) : At a d (H a) := by
    induction hge with
    | refl => exact ok
    | step hge ih => exact ih (descend lt hd hge same ok)
  have largest : At d d (H a) := by
    have eq : budget d d = (fun n => n) := funext fun n => Nat.mul_div_cancel _ hd
    rw [At,eq]
    exact full _ (subset_L (scale_L (cut_ok a) Verifier.in_L))
  exact eventual_exclusion (low ha hd) ⟨_,agree a⟩ (descent d (by omega) largest)

theorem hierarchy {a b d : Nat} (lt : a<b) (bd : b≤d) (ha : a*den≤d) :
    Proper (At a d) (At b d) := by
  obtain ⟨f,_,l,h⟩ := strict_witness lt bd ha
  exact ⟨monotone (Nat.le_of_lt lt) (by omega),f,l,h⟩

theorem above_RO {b d : Nat} (bp : 0<b) (bd : b≤d) :
    Proper RO (At b d) := by
  have e : At 0 d=RO := congrArg Limited (show budget 0 d = fun _ => 0 from funext fun n => by simp [budget])
  rw [←e]
  exact hierarchy bp bd (by simp)

#print axioms strict_witness
#print axioms hierarchy
#print axioms above_RO
end Phase7B.Rates
