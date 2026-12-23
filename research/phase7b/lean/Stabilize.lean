import Decider

/- A chain of growing subsets of a finite carrier. Its iteration rule
   preserves equality, so after |carrier| updates there are no more changes. -/
namespace Phase7B

variable {S : Type}

theorem filter_extend (xs : List S) (p q : S → Bool) (h : ∀ s, p s → q s) :
    (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    by_cases ha : p a=true
    · simpa [ha,h a ha] using ih.cons₂ a
    · by_cases hb : q a=true
      · simpa [ha,hb] using ih.cons a
      · simpa [ha,hb] using ih

theorem stable (xs : List S) (all : ∀ q, q∈xs) (V : Nat → S → Bool)
    (grow : ∀ i s, V i s → V (i+1) s)
    (preserve : ∀ i, V i=V (i+1) → V (i+1)=V (i+2)) :
    V xs.length=V (xs.length+1) := by
  let score (k : Nat) := (xs.filter (V k)).length
  have one (k : Nat) (h : V k ≠ V (k+1)) : score k < score (k+1) := by
    have sub := filter_extend xs _ _ (grow k)
    apply Nat.lt_of_le_of_ne sub.length_le
    intro e
    have he := sub.eq_of_length e
    apply h
    funext s
    have e1 : s ∈ xs.filter (V k) ↔ s ∈ xs.filter (V (k+1)) := by rw [he]
    apply Bool.eq_iff_iff.mpr
    simpa only [List.mem_filter,all,true_and] using e1
  have many (k : Nat) (h : V k ≠ V (k+1)) : k < score (k+1) := by
    induction k with
    | zero => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (one 0 h)
    | succ k ih =>
      exact Nat.lt_of_le_of_lt (ih (fun e => h (preserve k e))) (one _ h)
  exact Classical.byContradiction (fun h =>
    Nat.not_lt.mpr (List.length_filter_le _ xs) (many _ h))

#print axioms stable
end Phase7B
