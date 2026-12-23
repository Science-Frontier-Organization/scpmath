import Plateau

/- Uniform explicit padded witnesses against every sublinear budget at once.
   Little-o is expressed by eventual bounds for every reciprocal integer. -/
namespace Phase7B.Rates
open Uniform Probe

def sublinear (k : Nat → Nat) :=
    ∀ j : Nat, 0<j → ∃ N, ∀ n, N≤n → k n≤n/j

def sublinearClass : ClassOf := fun f => ∃ k, sublinear k ∧ Limited k f
def pad (c : Nat) := changed (fun n => n/c) hard

theorem pad_upper (c : Nat) : L (pad c) ∧ RR c (pad c) := by
  have k : Length (fun n => n/c) := len.div (Num.k _)
  exact ⟨scale_L k Verifier.in_L,scale_limit k (full _ (subset_L Verifier.in_L))⟩

theorem pad_lower {c} (p : 0<c) {k} (b : sublinear k) : ¬Limited k (pad c) := by
  intro h
  let U := fun n => n*c
  have le (n) : n≤U n := Nat.le_mul_of_pos_right n p
  have e : changed U (pad c) = hard := by
    funext n x
    exact propext (double_eq U (fun m => m/c) hard x (Nat.mul_div_cancel n p) (le n))
  have u := scale_limit (show Length U from len.mul (Num.k c)) h
  rw [e] at u
  obtain ⟨N,l⟩ := b (c*den) (Nat.mul_pos p den_pos)
  apply lower _ _ u
  refine ⟨N,fun n hn => ?_⟩
  have a := l (U n) (Nat.le_trans hn (le n))
  unfold U at a
  rw [←Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ p] at a
  exact a

theorem sublinear_gap {c} (p : 0<c) :
    Proper sublinearClass (RR c) ∧ L (pad c) ∧ ¬sublinearClass (pad c) := by
  have x := pad_upper c
  have nb : ¬sublinearClass (pad c) := fun ⟨_,b,u⟩ => pad_lower p b u
  exact ⟨⟨fun _ ⟨_,b,u⟩ => eventually_mono (b c p) _ u, _,x.2,nb⟩, x.1,nb⟩

theorem separated_at {a b d} (lt : a<b) (bd : b≤d) (ha : a*den≤d)
    {k u} (low : ∀ n, k n≤budget a d n) (high : ∀ n, budget b d n≤u n) :
    Proper (Limited k) (Limited u) ∧ ∃ f, L f ∧ Limited u f ∧ ¬Limited k f := by
  have a₁ := limited_mono _ _ low
  have b₁ := limited_mono _ _ high
  obtain ⟨f,l,g,h⟩ := strict_witness lt bd ha
  have up := b₁ _ g
  have no := mt (a₁ f) h
  exact ⟨⟨fun _ x => b₁ _ ((hierarchy lt bd ha).1 _ (a₁ _ x)),_,up,no⟩,f,l,up,no⟩

#print axioms sublinear_gap
#print axioms separated_at
end Phase7B.Rates
