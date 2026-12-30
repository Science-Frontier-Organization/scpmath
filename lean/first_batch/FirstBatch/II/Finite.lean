import FirstBatch.II.Pattern
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finite.Prod
import Mathlib.Data.List.OfFn

/-! # Cardinalities, finite-state interpretation and minimum cuts. -/

namespace FirstBatch.II

variable {X Y I : Type} {n : ℕ}

theorem State.finite {S : Type} (h : State S) : Finite S := by
  induction h with
  | truth | bool | unit => infer_instance
  | prod _ _ h g | fn _ _ h g => infer_instance

instance machineFinite {O : Type} (M : Machine X O) : Finite M.Q := M.small.finite

def wordEquiv (X : Type) (n : ℕ) : (Fin n → X) ≃ Word X n where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.val[i.val]'(by rw [w.property]; exact i.isLt)
  left_inv := by
    intro f
    funext i
    simp
  right_inv := by
    rintro ⟨w,h⟩
    subst n
    exact Subtype.ext (List.ofFn_getElem w)

instance wordFinite [Finite X] : Finite (Word X n) :=
  Finite.of_equiv _ (wordEquiv X n)

theorem card_word [Finite X] : Nat.card (Word X n) = Nat.card X ^ n := by
  rw [← Nat.card_congr (wordEquiv X n),Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

@[simp] theorem card_bits : Nat.card (Bits n) = 2^n := by
  simp [Bits,Nat.card_eq_fintype_card,Fintype.card_fun]

@[simp] theorem card_bool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]

theorem Expr.finite (a : Expr) : Finite a.compile.X ∧ Finite a.compile.Y := by
  induction a with
  | B => exact ⟨inferInstanceAs (Finite Bool),inferInstanceAs (Finite Bool)⟩
  | L a ih =>
    obtain ⟨hx,hy⟩ := ih
    change Finite (NewX a.compile.X) ∧ Finite (LY a.compile.Y)
    constructor <;> infer_instance
  | R a ih =>
    obtain ⟨hx,hy⟩ := ih
    change Finite (NewX a.compile.X) ∧ Finite (RY a.compile.Y)
    constructor <;> infer_instance

theorem Expr.alphabet (a : Expr) :
    Nat.card a.compile.X = 2^(2*a.depth+1) ∧ Nat.card a.compile.Y ≤ 2^(3*a.depth+1) := by
  induction a with
  | B =>
    change Nat.card Bool = 2 ∧ Nat.card Bool ≤ 2
    simp
  | L a ih =>
    change Nat.card (NewX a.compile.X) = 2^(2*(a.depth+1)+1) ∧
      Nat.card (LY a.compile.Y) ≤ 2^(3*(a.depth+1)+1)
    simp only [NewX,LY,Nat.card_prod,card_bool,ih.1]
    rw [show 2*(a.depth+1)+1 = 2*a.depth+1+2 by omega,
      show 3*(a.depth+1)+1 = 3*a.depth+1+3 by omega,
      pow_add _ _ 2,pow_add _ _ 3]
    have := ih.2
    omega
  | R a ih =>
    change Nat.card (NewX a.compile.X) = 2^(2*(a.depth+1)+1) ∧
      Nat.card (RY a.compile.Y) ≤ 2^(3*(a.depth+1)+1)
    simp only [NewX,RY,Nat.card_prod,card_bool,ih.1]
    rw [show 2*(a.depth+1)+1 = 2*a.depth+1+2 by omega,
      show 3*(a.depth+1)+1 = 3*a.depth+1+3 by omega,
      pow_add _ _ 2,pow_add _ _ 3]
    have := ih.2
    omega

theorem Chart.edges_finite [Finite X] (C : Chart X Y) : Finite C.net.Edge := by
  classical
  let f : Word X C.len → C.net.Paint := fun x => C.paint x.val
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨x,hx,h⟩ := C.ontoL c
    exact ⟨⟨x,C.lenL _ hx⟩,h⟩
  haveI : Finite C.net.Paint := Finite.of_surjective f hs
  refine Finite.of_injective (fun e : C.net.Edge => fun i => decide (i = e)) ?_
  intro i j h
  simpa using (congrFun h i).symm

theorem Chart.paths_finite [Finite Y] (C : Chart X Y) : Finite C.net.Path := by
  let f := fun p => (⟨Classical.choose (C.ontoR p),
    C.lenR _ (Classical.choose_spec (C.ontoR p)).1⟩ : Word Y C.len)
  apply Finite.of_injective f
  intro p q e
  have eq : Classical.choose (C.ontoR p) = Classical.choose (C.ontoR q) :=
    congrArg Subtype.val e
  have g := (Classical.choose_spec (C.ontoR p)).2
  rw [eq] at g
  exact C.unique _ _ _ g (Classical.choose_spec (C.ontoR q)).2

theorem Separated.finite_shapes [Finite X] {F : I → Chart X Y} (s : Separated F) (n : ℕ) :
    Finite { i // (F i).len = n } := by
  let f := fun i : { i // (F i).len = n } =>
    (⟨Classical.choose (F i).exists_left,
      ((F i).lenL _ (Classical.choose_spec (F i).exists_left)).trans i.2⟩ : Word X n)
  apply Finite.of_injective f
  intro i j e
  have eq : Classical.choose (F i).exists_left = Classical.choose (F j).exists_left :=
    congrArg Subtype.val e
  have g := Classical.choose_spec (F i).exists_left
  rw [eq] at g
  exact Subtype.ext (s.1 _ _ _ g (Classical.choose_spec (F j).exists_left))

namespace Net

variable (N : Net)

def Cut (a : ℕ) := ∃ f : Fin a → N.Edge, ∀ p, ∃ i, N.Uses p (f i)

theorem hasCut : N.Cut N.cap := ⟨N.cut,fun p => ⟨N.pick p,N.hit p⟩⟩

/-- Any edge cut contains a different edge from each packed path. -/
theorem minimal {a : ℕ} (h : N.Cut a) : N.cap ≤ a := by
  obtain ⟨f,hf⟩ := h
  let g := fun i => Classical.choose (hf (N.pack i))
  have inj : Function.Injective g := by
    intro i j e
    have hi : N.Uses (N.pack i) (f (g i)) := Classical.choose_spec (hf _)
    rw [e] at hi
    exact N.apart i j _ hi (Classical.choose_spec (hf _))
  simpa using Fintype.card_le_of_injective g inj

theorem packing_le {a : ℕ} (f : Fin a → N.Path)
    (h : ∀ i j e, N.Uses (f i) e → N.Uses (f j) e → i = j) : a ≤ N.cap := by
  have g : Function.Injective (N.pick ∘ f) := by
    intro i j he
    have hi := N.hit (f i)
    rw [show N.pick (f i) = N.pick (f j) from he] at hi
    exact h _ _ _ hi (N.hit _)
  simpa using Fintype.card_le_of_injective _ g

end Net
end FirstBatch.II
