import Std

/- Equalization in any finite ordered monoid. Uses one common element
   minimizing simultaneous two-sided divisibility, no choice of powers. -/
namespace Phase6B.Sandwich
open Classical
noncomputable section
variable {A : Type}

theorem minimal (D : A → A → Prop) (refl : ∀ a, D a a)
    (trans : ∀ a b c, D a b → D b c → D a c) (good : A → Prop)
    (L : List A) (s : A) (hs : good s) :
    ∃ x, good x ∧ D x s ∧ ∀ y ∈ L, good y → D y x → D x y := by
  induction L generalizing s with
  | nil => exact ⟨s,hs,refl s,by simp⟩
  | cons a l ih =>
    by_cases step : good a ∧ D a s
    · obtain ⟨x,gx,xa,small⟩ := ih a step.1
      refine ⟨x,gx,trans _ _ _ xa step.2,?_⟩
      intro y mem gy yx
      rcases List.mem_cons.mp mem with e | tail
      · subst y; exact xa
      · exact small y tail gy yx
    obtain ⟨x,gx,xs,small⟩ := ih s hs
    refine ⟨x,gx,xs,?_⟩
    intro y mem gy yx
    rcases List.mem_cons.mp mem with e | tail
    · subst y; exact False.elim (step ⟨gy,trans _ _ _ yx xs⟩)
    · exact small y tail gy yx

structure Ordered (A : Type) where
  elements : List A
  complete : ∀ x, x ∈ elements
  op : A → A → A
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  unit : A
  left : ∀ a, op unit a = a
  right : ∀ a, op a unit = a
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  antisym : ∀ a b, le a b → le b a → a=b
  monoL : ∀ a b c, le b c → le (op a b) (op a c)
  monoR : ∀ a b c, le a b → le (op a c) (op b c)

variable (M : Ordered A)
def divides (x y : A) := (∃ r, M.op y r = x) ∧ ∃ l, M.op l y = x

theorem div_refl (a : A) : divides M a a :=
  ⟨⟨M.unit,M.right a⟩,⟨M.unit,M.left a⟩⟩
theorem div_trans (a b c : A) (u : divides M a b) (v : divides M b c) :
    divides M a c := by
  obtain ⟨⟨r,er⟩,⟨l,el⟩⟩ := u
  obtain ⟨⟨s,es⟩,⟨d,ed⟩⟩ := v
  exact ⟨⟨M.op s r,by rw [←M.assoc,es,er]⟩,⟨M.op l d,by rw [M.assoc,ed,el]⟩⟩

def sand (e a : A) := M.op (M.op e a) e
theorem sand_div (e a : A) : divides M (sand M e a) e :=
  ⟨⟨M.op a e,(M.assoc _ _ _).symm⟩,⟨M.op e a,rfl⟩⟩

theorem small : ∃ e, ∀ a b, divides M (sand M e a) (sand M e b) := by
  obtain ⟨e,_,_,min⟩ := minimal (divides M) (div_refl M) (div_trans M)
    (fun _ => True) M.elements M.unit trivial
  exact ⟨e,fun a b => div_trans M _ e _ (sand_div M e a)
     (min _ (M.complete _) trivial (sand_div M e b))⟩

def seqR (a r : A) : Nat → A
  | 0 => a
  | k+1 => M.op (seqR a r k) r

theorem stable (a r : A) (le : M.le a (M.op a r)) :
    ∃ n, seqR M a r n = seqR M a r (n+1) := by
  have rise : ∀ n, M.le (seqR M a r n) (seqR M a r (n+1)) := by
    intro n
    induction n with
    | zero => exact le
    | succ n ih => exact M.monoR _ _ r ih
  obtain ⟨x,⟨n,en⟩,_,mx⟩ := minimal (fun a b => M.le b a) M.refl
    (fun _ _ _ u v => M.trans _ _ _ v u)
    (fun y => ∃ n, seqR M a r n = y) M.elements a ⟨0,rfl⟩
  subst x
  exact ⟨n,M.antisym _ _ (rise n) (mx _ (M.complete _) ⟨n+1,rfl⟩ (rise n))⟩

theorem comparable (a b : A) (le : M.le a b) (ab : divides M a b)
    (ba : divides M b a) : a=b := by
  obtain ⟨l,el⟩ := ab.2
  obtain ⟨r,er⟩ := ba.1
  have back : ∀ n, M.op l (seqR M a r (n+1)) = seqR M a r n := by
    intro n
    induction n with
    | zero => change M.op l (M.op a r) = a; rw [er,el]
    | succ n ih =>
      change M.op l (M.op (seqR M a r (n+1)) r) = M.op (seqR M a r n) r
      rw [←M.assoc,ih]
  obtain ⟨n,en⟩ := stable M a r (by rw [er]; exact le)
  induction n with
  | zero => exact en.trans er
  | succ n ih =>
    have ee := congrArg (M.op l) en
    rw [back n,back (n+1)] at ee
    exact ih ee

theorem equalize : ∃ e, ∀ a b, M.le a b → sand M e a = sand M e b := by
  obtain ⟨e,good⟩ := small M
  exact ⟨e,fun a b le => comparable M _ _ (M.monoR _ _ e (M.monoL e a b le))
    (good a b) (good b a)⟩

#print axioms small
#print axioms comparable
#print axioms equalize
end
end Phase6B.Sandwich
