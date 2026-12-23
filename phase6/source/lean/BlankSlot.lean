import Std

/- No semigroup is needed for this stronger, bounded-length form. -/
namespace Phase6B.BlankSlot
open Classical
noncomputable section
variable {A D : Type}

def put (f : Nat → A) (i : Nat) (a : A) : Nat → A :=
  fun j => if i=j then a else f j

theorem plateau (base : A) (d : (Nat → A) → D) (weight : D → Nat) (n : Nat)
    (cap : ∀ f, weight (d f) ≤ n)
    (strict : ∀ f i a, i≤n → f i=base → d f ≠ d (put f i a) →
        weight (d f) < weight (d (put f i a))) :
    ∃ f i, i≤n ∧ f i=base ∧ (∀ j, n<j → f j=base) ∧ ∀ a, d (put f i a) = d f := by
  apply byContradiction
  intro none
  have steps : ∀ k, k≤n+1 → ∃ f, k ≤ weight (d f) ∧ ∀ j, k≤j → f j=base := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => base,by omega,by intros; rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨f,b,empty⟩ := ih (by omega)
      have e : f k=base := empty k (by omega)
      have pick : ∃ a, d f ≠ d (put f k a) := by
        apply byContradiction
        intro bad
        apply none
        refine ⟨f,k,by omega,e,fun j nj => empty j (by omega),?_⟩
        intro a
        apply Eq.symm
        exact byContradiction (fun h => bad ⟨a,h⟩)
      obtain ⟨a,ne⟩ := pick
      have grow := strict f k a (by omega) e ne
      refine ⟨put f k a,by omega,?_⟩
      intro j hj
      rw [put,if_neg (show k ≠ j by omega)]
      exact empty j (by omega)
  obtain ⟨f,h,_⟩ := steps (n+1) (by omega)
  have := cap f
  omega

def tally (f : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + if f n then 1 else 0

theorem cap_tally (f : Nat → Prop) (n : Nat) : tally f n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tally]
    split <;> omega

theorem ordered {f g : Nat → Prop} (inc : ∀ i, f i → g i) (n : Nat) :
    tally f n ≤ tally g n ∧ (tally f n=tally g n → ∀ i, i<n → g i → f i) := by
  induction n with
  | zero => exact ⟨by simp [tally],by intros; omega⟩
  | succ n ih =>
    have s := ih.1
    have q := inc n
    rw [tally,tally]
    have b : (if f n then 1 else 0 : Nat) ≤ (if g n then 1 else 0 : Nat) := by
      split <;> split <;> first | omega | contradiction | exact False.elim (by solve_by_elim)
    refine ⟨by omega,?_⟩
    intro e i hi gi
    by_cases same : i=n
    · subst i
      rw [if_pos gi] at e
      split at e <;> first | omega | assumption
    exact ih.2 (by omega) i (by omega) gi

theorem blank_slot (base : A) (d : (Nat → A) → Nat → Prop) (n : Nat)
    (cap : ∀ f k, d f k → k<n)
    (mono : ∀ f i a, i≤n → f i=base → ∀ k, d f k → d (put f i a) k) :
    ∃ f i, i≤n ∧ f i=base ∧ (∀ j, n<j → f j=base) ∧ ∀ a, d (put f i a) = d f := by
  apply plateau base d (fun w => tally w n) n (fun f => cap_tally _ _)
  intro f i a hi e diff
  have inc := mono f i a hi e
  obtain ⟨le,eq⟩ := ordered inc n
  apply Nat.lt_of_le_of_ne le
  intro tt
  apply diff
  funext k
  exact propext ⟨inc k,fun h => eq tt k (cap _ _ h) h⟩

#print axioms plateau
#print axioms ordered
#print axioms blank_slot
end
end Phase6B.BlankSlot
