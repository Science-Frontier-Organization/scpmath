import Std

/- Paths over a graph of background runs. On each side, the two read
   coordinates can follow the corresponding background paths for free.
   A path carries a natural cost and a flag for a nonempty/marked word.
   Zero-priced dense padding may set the flag. -/
namespace ResetCost
variable {V B D : Type}

inductive Walk (e : V → V → Nat → Bool → Prop) :
    V → V → Nat → Bool → Prop where
 | nil (v) : Walk e v v 0 false
 | cons {x y z a b f g} : e x y a f → Walk e y z b g →
     Walk e x z (a+b) (f || g)

variable {e : V → V → Nat → Bool → Prop}

theorem append {x y z : V} {a b f g}
    (p : Walk e x y a f) (q : Walk e y z b g) :
    Walk e x z (a+b) (f || g) := by
  induction p with
  | nil => simpa using q
  | cons i _ ih =>
    simpa only [Nat.add_assoc, Bool.or_assoc] using Walk.cons i (ih q)

inductive Steps (r : B → B → Prop) : B → B → Prop where
 | nil (v) : Steps r v v
 | cons {x y z} : r x y → Steps r y z → Steps r x z

variable {r : B → B → Prop}

def Same (r : B → B → Prop) (x y : B) : Prop :=
  Steps r x y ∧ Steps r y x

theorem lift0 (u : B → V)
    (h : ∀ x y, r x y → ∃ f, e (u x) (u y) 0 f)
    {x y} (p : Steps r x y) :
    ∃ f, Walk e (u x) (u y) 0 f := by
  induction p with
  | nil v => exact ⟨_,Walk.nil _⟩
  | cons j _ ih =>
    obtain ⟨f,a⟩ := h _ _ j
    obtain ⟨g,b⟩ := ih
    exact ⟨f || g,Walk.cons a b⟩

/-- Allow initial and final diagonals to differ within a component.
    Equivalent to requiring one specified diagonal at both ends.
    In sparse mode all positive/marked costs are preserved EXACTLY.
    In dense mode the boolean tracks whether at least one column is used. -/
theorem transport (left right : B → V) (diag : D → B)
    (hL : ∀ x y, r x y → ∃ f, e (left x) (left y) 0 f)
    (hR : ∀ x y, r x y → ∃ f, e (right x) (right y) 0 f)
    (a : D) (c : Nat) :
    (∃ u v, Same r (diag a) (diag u) ∧ Same r (diag a) (diag v) ∧
           Walk e (left (diag u)) (right (diag v)) c true) ↔
    Walk e (left (diag a)) (right (diag a)) c true := by
  constructor
  · rintro ⟨u,v,h1,h2,p⟩
    obtain ⟨f,l⟩ := lift0 left hL h1.1
    obtain ⟨g,t⟩ := lift0 right hR h2.2
    simpa using append l (append p t)
  · intro p
    have h : Same r (diag a) (diag a) := ⟨.nil _,.nil _⟩
    exact ⟨a,a,h,h,p⟩

#print axioms transport
end ResetCost
