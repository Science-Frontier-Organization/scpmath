import Rooted

/- Boolean DAG evaluation with independent input tables. Off-domain coordinates
   have no effect. A query names a vertex and assigns bits to its children. -/
namespace Phase6B.Dag
open Classical Phase6B.Rooted
noncomputable section
variable {W Q : Type}

structure Graph (W : Type) where
  nodes : List W
  inputs : W → List W
  root : W

variable (D : Graph W)

def Proper :=
  2 ≤ D.nodes.length ∧ D.nodes.Nodup ∧ D.root ∈ D.nodes ∧
  (∀ x ∈ D.nodes, (D.inputs x).Nodup ∧ (D.inputs x).length ≤ 2) ∧
  (∃ a : W → Nat, ∀ x ∈ D.nodes, ∀ y ∈ D.inputs x, y ∈ D.nodes ∧ a y < a x) ∧
  (∀ d : W → Prop, d D.root → (∀ x y, d x → y ∈ D.inputs x → d y) →
    ∀ x ∈ D.nodes, d x)

abbrev Input (W : Type) := W → (W → Bool) → Bool

def Local (t : Input W) := ∀ x ∈ D.nodes, ∀ a b, (∀ y ∈ D.inputs x, a y = b y) →
    t x a = t x b

def Values (t : Input W) (v : W → Bool) := ∀ x ∈ D.nodes, t x v = v x

def rounds (t : Input W) : Nat → W → Bool
  | 0 => fun _ => false
  | i+1 => fun x => t x (rounds t i)

theorem evaluate (dag : Proper D) (t : Input W) (locality : Local D t) :
    ∃ v, Values D t v ∧ ∀ u, Values D t u → ∀ x ∈ D.nodes, u x = v x := by
  obtain ⟨_,_,_,_,⟨a,order⟩,_⟩ := dag
  obtain ⟨b,large⟩ := finite_max D.nodes a
  have stable (n : Nat) : ∀ x ∈ D.nodes, a x < n → rounds t (n+1) x = rounds t n x := by
    induction n with
    | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      intro x mem less
      apply locality x mem
      intro y hy
      obtain ⟨inY,h⟩ := order x mem y hy
      exact ih y inY (by omega)
  have eq (u : W → Bool) (sol : Values D t u) (n : Nat) :
      ∀ x ∈ D.nodes, a x < n → u x = rounds t n x := by
    induction n with
    | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      intro x mem less
      rw [← sol x mem]
      apply locality x mem
      intro y hy
      obtain ⟨inY,h⟩ := order x mem y hy
      exact ih y inY (by omega)
  exact ⟨rounds t b, fun x hx => stable b x hx (large x hx),
    fun u sol x hx => eq u sol b x hx (large x hx)⟩

theorem unique (dag : Proper D) {t : Input W} {u v : W → Bool}
    (loc : Local D t) (a : Values D t u) (b : Values D t v) :
    ∀ x ∈ D.nodes, u x = v x := by
  obtain ⟨_,_,same⟩ := evaluate D dag t loc
  exact fun x m => (same u a x m).trans (same v b x m).symm

structure Program (Q W : Type) where
  start : Q → Prop
  goal : Q → Prop
  test : Q → W → (W → Bool) → Bool → Q → Prop
  silent : Q → Q → Prop

variable (B : Program Q W)

def Checks (t : Input W) (p q : Q) :=
  ∃ x address, x ∈ D.nodes ∧ B.test p x address (t x address) q

inductive Run (t : Input W) : Q → Q → Prop
  | refl {p} : Run t p p
  | cons {p q r} : (Checks D B t p q ∨ B.silent p q) → Run t q r → Run t p r

def Accept (t : Input W) := ∃ p q, B.start p ∧ Run D B t p q ∧ B.goal q

def Correct := ∀ t, Local D t → ∀ v, Values D t v → (Accept D B t ↔ v D.root=true)

def Thrifty := ∀ t, Local D t → ∀ v, Values D t v → v D.root=true →
    ∀ p i j q x a, B.start p → Run D B t p i → x ∈ D.nodes →
      B.test i x a (t x a) j → Run D B t j q → B.goal q →
      ∀ y ∈ D.inputs x, a y = v y

#print axioms evaluate
#print axioms unique

end
end Phase6B.Dag
