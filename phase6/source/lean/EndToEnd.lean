import Family
import Honest

/- A single finite statement with all gadget obligations and nonvacuity.
   The very same encoded input family admits a one-bit unrestricted test.
   This last assertion concerns the promise only. -/
namespace Phase6B.EndToEnd
open Classical Phase6B.Guard Phase6B.Binary Phase6B.Honest Phase6B.Family
noncomputable section

theorem one_bit {V : Type} (P : V → List V) (z : V) :
    ∃ x : Gate V, Valid P x ∧
      ∀ f, read P f (fun _ => true) x = val P f (output P z) := by
  obtain ⟨pat,ok,_⟩ := pattern_exists (P z) (fun _ => true)
  exact ⟨.data z pat,ok,fun f => (out P f z).symm⟩

theorem separation {r : Nat} (hr : 0 < r) :
    ∃ (P : Node (64*r) → List (Node (64*r))) (z : Node (64*r))
      (codes : List (Gate (Node (64*r)))),
    codes.length ≤ (64*r+2)*(64*r+1)*cap (64*130+1) ∧
    Valid P (output P z) ∧
    (∀ x, Valid P x → x ∈ codes) ∧
    (∀ x, (kids P x).length ≤ 2) ∧
    (∀ x, Valid P x → ∀ y ∈ kids P x, Valid P y ∧
      (rank (owner y) < rank (owner x) ∨
       (owner y=owner x ∧ stage P y < stage P x))) ∧
    (∀ f x a b, (∀ y ∈ kids P x, a y=b y) → read P f a x=read P f b x) ∧
    (∀ f x, Valid P x → read P f (val P f) x = val P f x) ∧
    (∀ f, val P f (output P z)=f z) ∧
    (∃ x, Valid P x ∧ ∀ f, read P f (fun _ => true) x = val P f (output P z)) ∧
    (∃ (B : Machine (State (Node (64*r))) (Node (64*r)))
       (states : List (State (Node (64*r)))),
        solves P B z ∧ honest P B z ∧ ∀ q, q ∈ states) ∧
    ∀ (Q : Type) (B : Machine Q (Node (64*r))), solves P B z → honest P B z →
      ∀ states : List Q, (∀ q, q ∈ states) → 2^(17*r) < states.length := by
  obtain ⟨P,z,L,_,topo,_,size,mem,deg,eval,outcome,lb⟩ := finite_binary hr
  exact ⟨P,z,L,size,Nat.le_refl _,mem,deg,fun _ h _ k => earlier P rank topo h k,
    fun f x _ _ same => depends P f x same,eval,outcome,one_bit P z,
    nonempty P z (nodes _) node_mem,lb⟩

#print axioms one_bit
#print axioms separation

end
end Phase6B.EndToEnd
