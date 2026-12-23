import Decider

namespace Phase7B.Uniform
open Phase6B.Windows Phase6B.Ports Phase6B.Shift

theorem fold_eq (op : Logic) (z : Bool) (f g : Nat → Bool) (k : Nat)
    (h : ∀ i, i<k → f i=g i) : foldBits op z f k = foldBits op z g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [foldBits,foldBits,ih (fun i hi => h _ (Nat.lt_succ_of_lt hi)),h _ (Nat.lt_succ_self _)]

theorem sum_bits (k : Nat) (f : Nat → Bool) :
    foldBits Bool.xor false f k = parity (List.finRange k) (fun i => f i.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [foldBits,ih,List.finRange_succ_last,parity_append,parity_map]
    congr 1
    exact (Bool.xor_false (f k)).symm

theorem sum_fin (k : Nat) (f : Nat → Bool) (g : Bits k)
    (h : ∀ i : Fin k, f i.val = g i) :
    foldBits Bool.xor false f k = parity (List.finRange k) g := by
  rw [sum_bits]
  exact congrArg (parity _) (funext h)

theorem all_fin (k : Nat) (f : Nat → Bool) :
    foldBits and true f k=true ↔ ∀ i : Fin k, f i.val=true := by
  suffices ∀ m, foldBits and true f m=true ↔ ∀ i, i<m → f i=true by
    rw [this]
    exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  intro m
  induction m with
  | zero => simp [foldBits]
  | succ m ih =>
    rw [foldBits,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,a⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | rfl
      · exact h i l
      · exact a
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),h m (Nat.lt_succ_self _)⟩

theorem act_sum (k : Nat) (x s : Seq) (t : Nat) :
    foldBits Bool.xor false (fun i => x i && s (t+i)) k = act k x s t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [foldBits,ih]; rfl

theorem act_eq {m : Nat} (x : Bits m) (s : Seq) (t : Nat) (f : Nat → Bool)
    (h : ∀ i : Fin m, f i.val = (x i && s (t+i.val))) :
    foldBits Bool.xor false f m = act m (pad x) s t := by
  rw [← act_sum]
  apply fold_eq
  intro i hi
  rw [h ⟨i,hi⟩]
  simp [pad,hi]

#print axioms sum_fin
#print axioms act_eq
end Phase7B.Uniform
