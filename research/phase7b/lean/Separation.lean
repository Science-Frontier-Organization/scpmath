import ShiftTest
import TapeMachine

namespace Phase7B

def Sub (A B : ClassOf) := ∀ f, A f → B f
def Proper (A B : ClassOf) := Sub A B ∧ ∃ f, B f ∧ ¬ A f

namespace Uniform

theorem limited_mono (k r : Nat → Nat) (h : ∀ n, k n≤r n) : Sub (Limited k) (Limited r) := by
  rintro f ⟨P,b,e⟩
  refine ⟨P,?_,e⟩
  intro n x hx
  obtain ⟨t,w,l⟩ := b n x hx
  exact ⟨t,w,Nat.le_trans l (h n)⟩

theorem separation (k : Nat → Nat) (h : ∃ N, ∀ n, N≤n → k n ≤ quota n) :
    L hard ∧ ¬ Limited k hard ∧ ¬ Sub L (Limited k) ∧ Proper (Limited k) NL := by
  have hn := lower k h
  exact ⟨Verifier.in_L,hn,fun he => hn (he hard Verifier.in_L),
    fun _ => subset_NL k,hard,subset_L Verifier.in_L,hn⟩

theorem read_once : ¬ Sub L RO ∧ Proper RO NL :=
  (separation (fun _ => 0) ⟨0,fun _ _ => Nat.zero_le _⟩).2.2

theorem linear_rate : den>0 ∧ ¬ Sub L (RR den) ∧ Proper (RR den) NL :=
  ⟨den_pos,(separation quota ⟨0,fun _ _ => Nat.le_refl _⟩).2.2⟩

theorem against_tape :
    L hard ∧ ¬ TapeMachine.Class quota hard :=
  ⟨Verifier.in_L,TapeMachine.separation quota ⟨0,fun _ _ => Nat.le_refl _⟩⟩

/- Transitivity with any independently proved inclusion. The deterministic
   table construction in Reachability instantiates this interface. -/
theorem outer (D : ClassOf) (hD : Sub NL D)
    (k : Nat → Nat) (h : ∃ N, ∀ n, N≤n → k n ≤ quota n) :
    Proper (Limited k) D :=
  ⟨fun f hf => hD f (subset_NL k hf), hard,hD hard (subset_L Verifier.in_L), lower k h⟩

#print axioms read_once
#print axioms linear_rate
#print axioms against_tape
#print axioms outer
end Uniform
end Phase7B
