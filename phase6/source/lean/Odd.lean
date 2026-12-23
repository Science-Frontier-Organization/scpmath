import Std

namespace Phase6B.Odd

/- Paths are in the edge relation provided by the caller. Instantiate with
   symmetric relations for undirected graphs. -/
inductive Conn {A : Type} (E : A → A → Prop) : A → A → Prop where
  | refl (x) : Conn E x x
  | next {x y z} : Conn E x y → E y z → Conn E x z

variable {A V : Type} {E : A → A → Prop} {F : V → V → Prop}
theorem trans {x y z} (h : Conn E x y) (k : Conn E y z) : Conn E x z := by
  induction k with
  | refl => exact h
  | next _ e ih => exact .next ih e

theorem project {x y : A} (f : A → V)
    (proj : ∀ u v, E u v → f u = f v ∨ F (f u) (f v))
    (h : Conn E x y) : Conn F (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | next _ e ih =>
    rcases proj _ _ e with eq|he
    · exact eq ▸ ih
    · exact .next ih he

theorem lift {f : A → V} (cluster : ∀ u v, f u = f v → Conn E u v)
    (edge : ∀ i j, F i j → ∃ u v, f u = i ∧ f v = j ∧ E u v)
    {i j} (h : Conn F i j) :
    ∀ u v, f u = i → f v = j → Conn E u v := by
  induction h with
  | refl => exact fun u v hu hv => cluster u v (hu.trans hv.symm)
  | next _ e ih =>
    intro u v hu hv
    obtain ⟨a,b,ha,hb,he⟩ := edge _ _ e
    exact trans (.next (ih u a hu ha) he) (cluster b v (hb.trans hv.symm))

theorem compressed (f : A → V) (cluster : ∀ u v, f u = f v → Conn E u v)
    (proj : ∀ u v, E u v → f u = f v ∨ F (f u) (f v))
    (edge : ∀ i j, F i j → ∃ u v, f u = i ∧ f v = j ∧ E u v)
    (x y : A) : Conn E x y ↔ Conn F (f x) (f y) :=
  ⟨project f proj, fun h => lift cluster edge h x y rfl rfl⟩

theorem odd_sizes (sizes : List Nat) (odd : ∀ x ∈ sizes, x % 2 = 1) :
    sizes.sum % 2 = sizes.length % 2 := by
  induction sizes with
  | nil => rfl
  | cons x xs ih =>
    have hx := odd x (by simp)
    have hi := ih (fun y hy => odd y (by simp [hy]))
    rw [List.sum_cons, List.length_cons]
    omega

theorem even_padding (a k : Nat) : (a + 2*k) % 2 = a % 2 := by omega

/- Conflict graph on the matching pairs. If a negative edge is free,
   both of its pairs are retained. -/
theorem survives {P : Type} (pair : A → P) (chosen : P → Prop)
    (negative free : A → A → Prop) (conflict : P → P → Prop)
    (link : ∀ a b, negative a b → conflict (pair a) (pair b))
    (inside : ∀ a b, free a b → chosen (pair a) ∧ chosen (pair b))
    (indep : ∀ i j, chosen i → chosen j → ¬conflict i j) :
    ∀ a b, negative a b → ¬free a b := by
  intro a b hn hf
  exact indep _ _ (inside a b hf).1 (inside a b hf).2 (link a b hn)

#print axioms compressed
#print axioms odd_sizes
#print axioms even_padding
#print axioms survives
end Phase6B.Odd
