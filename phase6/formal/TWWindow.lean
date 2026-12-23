import Semantic

/- TW3, the finite intersection estimate after the transcript step.
   The proof starts with two kinds of first-attainment marks. It does
   not posit any rank statement or any automata simulation result. -/
namespace Phase6C.Window
open Classical Phase6B.Semantic
noncomputable section
variable {E F Q : Type}

abbrev Mark (Q : Type) := Nat × Q

structure Data (E F Q : Type) where
  reach : Mark Q → Mark Q → Prop
  trans : ∀ a b c, reach a b → reach b c → reach a c
  front : E → F → Mark Q → Prop
  back : E → F → Mark Q → Prop
  unique : ∀ a b i x y, front a b (i,x) → front a b (i,y) → x=y
  up : ∀ a b i j, front a b i → front a b j → i.1 < j.1 → reach i j
  down : ∀ a b i j, back a b i → back a b j → i.1 < j.1 → reach j i
  safe : ∀ a b i, front a b i → ¬ reach i i
  starts : List E
  outs : E → List F
  ins : F → List E
  scope : ∀ a b u c i, front a b i → back u c i →
    a ∈ starts ∧ b ∈ outs a ∧ c ∈ outs a ∧ u ∈ ins c

variable (D : Data E F Q)

def common (i : Mark Q) (a : E) (b c : F) (u : E) : Prop :=
  D.front a b i ∧ D.back u c i

theorem no_two {i j : Mark Q} {a u : E} {b c : F}
    (x : common D i a b c u) (y : common D j a b c u) : i=j := by
  have h : i.1=j.1 := by
    by_cases lt : i.1 < j.1
    · exact False.elim (D.safe _ _ _ x.1 (D.trans _ _ _
        (D.up _ _ _ _ x.1 y.1 lt) (D.down _ _ _ _ x.2 y.2 lt)))
    by_cases gt : j.1 < i.1
    · exact False.elim (D.safe _ _ _ y.1 (D.trans _ _ _
        (D.up _ _ _ _ y.1 x.1 gt) (D.down _ _ _ _ y.2 x.2 gt)))
    omega
  rcases i with ⟨t,p⟩
  rcases j with ⟨s,q⟩
  change t=s at h
  subst s
  have := D.unique a b t p q x.1 y.1
  subst q
  rfl

theorem shared_bound (L : List (Mark Q)) (n d : Nat)
    (nd : L.Nodup)
    (cov : ∀ i ∈ L, ∃ a b c u, common D i a b c u)
    (sz : D.starts.length ≤ 2*n)
    (out : ∀ a, (D.outs a).length ≤ d)
    (inn : ∀ c, (D.ins c).length ≤ d) :
    L.length ≤ (2*n)*(d*(d*d)) := by
  let A := fun a i => ∃ b c u, common D i a b c u
  let B := fun a b i => ∃ c u, common D i a b c u
  let C := fun a b c i => ∃ u, common D i a b c u
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ sz)
  apply cover_len L D.starts A
  · intro i hi
    obtain ⟨a,b,c,u,h⟩ := cov i hi
    exact ⟨a,(D.scope _ _ _ _ _ h.1 h.2).1,b,c,u,h⟩
  intro a _
  let L1 := select L (A a)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (out a))
  apply cover_len L1 (D.outs a) (B a)
  · intro i hi
    obtain ⟨b,c,u,h⟩ := (sel_mem.mp hi).2
    exact ⟨b,(D.scope _ _ _ _ _ h.1 h.2).2.1,c,u,h⟩
  intro b _
  let L2 := select L1 (B a b)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (out a))
  apply cover_len L2 (D.outs a) (C a b)
  · intro i hi
    obtain ⟨c,u,h⟩ := (sel_mem.mp hi).2
    exact ⟨c,(D.scope _ _ _ _ _ h.1 h.2).2.2.1,u,h⟩
  intro c _
  let L3 := select L2 (C a b c)
  apply Nat.le_trans _ (inn c)
  rw [←Nat.mul_one (D.ins c).length]
  apply cover_len L3 (D.ins c) (fun u i => common D i a b c u)
  · intro i hi
    obtain ⟨u,h⟩ := (sel_mem.mp hi).2
    exact ⟨u,(D.scope _ _ _ _ _ h.1 h.2).2.2.2,h⟩
  intro u _
  exact at_most_one _ (sel_nd (sel_nd (sel_nd (sel_nd nd _) _) _) _)
    (fun _ hi _ hj => no_two D (sel_mem.mp hi).2 (sel_mem.mp hj).2)

#print axioms no_two
#print axioms shared_bound
end
end Phase6C.Window
