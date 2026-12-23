import CacheExact

namespace Phase7B.Uniform
open Probe

theorem drop_one (k : Nat → Nat) : Sub (Limited (fun n => k n+1)) (Limited k) := by
  rintro f ⟨P,h,rfl⟩
  obtain ⟨A,_,he⟩ := memoize P
  have eq : A.language=P.language := by
    funext n x
    apply propext
    rw [Success.language,Success.language]
    constructor
    · rintro ⟨t,u⟩
      obtain ⟨_,r,_,v,_⟩ := (he x t).mp u
      exact ⟨r,v⟩
    · rintro ⟨t,u⟩
      exact ⟨_,(he x _).mpr ⟨n,t,Nat.le_refl _,u,rfl⟩⟩
  refine ⟨A,?_,eq⟩
  intro n x w
  have y : P.language n x := eq ▸ (show A.language n x from w)
  obtain ⟨t,r,b⟩ := h n x y
  obtain ⟨i,l,z⟩ := can_save (k n) t b
  exact ⟨_,(he _ _).mpr ⟨i,t,l,r,rfl⟩,z⟩

theorem add_constant (k : Nat → Nat) (c : Nat) :
    Limited (fun n => k n+c) = Limited k := by
  induction c with
  | zero => rfl
  | succ c ih =>
    funext f
    apply propext
    exact ⟨fun h => (congrFun ih f) ▸ drop_one (fun n => k n+c) f h,
      limited_mono _ _ (fun n => Nat.le_add_right _ _) f⟩

theorem constant (c : Nat) : Limited (fun _ => c) = RO := by
  simpa [RO] using add_constant (fun _ => 0) c

theorem eventually_mono {k u : Nat → Nat} (h : ∃ N, ∀ n, N≤n → k n≤u n) :
    Sub (Limited k) (Limited u) := by
  obtain ⟨N,w⟩ := h
  rintro f ⟨P,b,rfl⟩
  rw [← add_constant u N]
  refine ⟨P,?_,rfl⟩
  intro n x a
  obtain ⟨t,r,s⟩ := b _ _ a
  refine ⟨t,r,?_⟩
  rcases Nat.lt_or_ge n N with hn | hn
  · exact Nat.le_trans (total_cost t) (Nat.le_trans (Nat.le_of_lt hn) (Nat.le_add_left ..))
  · exact Nat.le_trans s (Nat.le_trans (w n hn) (Nat.le_add_right ..))

#print axioms add_constant
#print axioms constant
#print axioms eventually_mono
end Phase7B.Uniform
