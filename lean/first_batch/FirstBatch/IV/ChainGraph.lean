import FirstBatch.IV.HistoryBook
import Mathlib.Logic.Relation

/-! # The ordered chain graph in §2.4

There is one vertex per row, in addition to the sink. Position zero in
each outgoing list is the immediately preceding vertex. Each of the other
positions may point to any earlier vertex, including another child's target.
-/

open FirstBatch.IV.Checks
open scoped Classical

namespace FirstBatch.IV.Chain

noncomputable section

/-- An entry of row i records the local target of an edge from vertex i+1.
The local codomain allows precisely the earlier vertices. -/
abbrev Graph (b n : ℕ) :=
  {g : (i : Fin n) → Fin (b+1) → Fin (i.val + 1) // ∀ i, g i 0 = Fin.last i.val}

variable {b n : ℕ}

def encode (u : Book b n) : Graph b n :=
  ⟨fun i => Fin.cases (Fin.last i.val) (u i),fun _ => by simp⟩

def forget (g : Graph b n) : Book b n := fun i j => g.val i j.succ

@[simp] theorem forget_encode (u : Book b n) : forget (encode u) = u := by
  funext i j
  simp [forget,encode]

@[simp] theorem encode_forget (g : Graph b n) : encode (forget g) = g := by
  apply Subtype.ext
  funext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [encode,g.property i]
  · simp [encode,forget]

def bookEquiv (b n : ℕ) : Book b n ≃ Graph b n :=
  ⟨encode,forget,forget_encode,encode_forget⟩

instance inhab (b n : ℕ) : Nonempty (Graph b n) := ⟨encode (fun _ _ => 0)⟩

theorem graph_count (b n : ℕ) : Fintype.card (Graph b n) = n.factorial^b := by
  rw [← Fintype.card_congr (bookEquiv b n),numBooks]

def child (g : Graph b n) (i : Fin n) (j : Fin (b+1)) : Fin (n+1) :=
  (g.val i j).castLE (Nat.succ_le_succ i.isLt.le)

@[simp] theorem child_first (g : Graph b n) (i : Fin n) :
    child g i 0 = i.castSucc := by
  rw [child,g.property]
  rfl

@[simp] theorem child_other (g : Graph b n) (i : Fin n) (j : Fin b) :
    (child g i j.succ).val = (forget g i j).val := rfl

def edge (g : Graph b n) (u v : Fin (n+1)) : Prop :=
  ∃ i : Fin n, ∃ j : Fin (b+1), u = i.succ ∧ v = child g i j

def first (u v : Fin (n+1)) : Prop :=
  ∃ i : Fin n, u = i.succ ∧ v = i.castSucc

lemma first_edge (g : Graph b n) {u v : Fin (n+1)} (h : first u v) : edge g u v := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact ⟨i,0,rfl,(child_first g i).symm⟩

theorem first_iff {u v : Fin (n+1)} : first u v ↔ u.val = v.val+1 := by
  constructor
  · rintro ⟨i,rfl,rfl⟩
    rfl
  · intro e
    exact ⟨⟨v.val,by omega⟩,Fin.ext e,rfl⟩

theorem edge_lt {g : Graph b n} {u v : Fin (n+1)} (h : edge g u v) : v < u := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  exact (g.val i j).isLt

lemma reach_lt {R : Fin (n+1) → Fin (n+1) → Prop}
    (h : ∀ {x y}, R x y → y < x) {u v : Fin (n+1)}
    (p : Relation.TransGen R u v) : v < u := by
  induction p with
  | single he => exact h he
  | tail _ he ih => exact (h he).trans ih

/-- Visiting first children alone gives the spanning path. -/
theorem first_path {u v : Fin (n+1)} : Relation.TransGen first u v ↔ v < u := by
  refine ⟨reach_lt (fun h => by have := first_iff.mp h; omega),fun h => ?_⟩
  have aux (k : ℕ) (w : Fin (n+1)) (e : w.val = v.val + k + 1) :
      Relation.TransGen first w v := by
    induction k generalizing w with
    | zero => exact .single (first_iff.mpr e)
    | succ k ih =>
      let t : Fin (n+1) := ⟨v.val+k+1,by omega⟩
      apply Relation.TransGen.head _ (ih t rfl)
      exact first_iff.mpr (by dsimp [t]; omega)
  exact aux (u.val - v.val - 1) u (by omega)

theorem path (g : Graph b n) (u v : Fin (n+1)) :
    Relation.TransGen (edge g) u v ↔ v < u :=
  ⟨reach_lt edge_lt,fun h => (first_path.mpr h).mono (fun _ _ => first_edge g)⟩

theorem acyclic (g : Graph b n) (u : Fin (n+1)) : ¬ Relation.TransGen (edge g) u u := by
  rw [path]
  exact lt_irrefl _

theorem sink_iff (g : Graph b n) (u : Fin (n+1)) : (∀ v, ¬edge g u v) ↔ u = 0 := by
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  constructor
  · intro h
    by_contra he
    let v : Fin (n+1) := ⟨u.val-1,by omega⟩
    exact h v (first_edge g (first_iff.mpr (by dsimp [v]; omega)))
  · rintro rfl v hv
    have := edge_lt hv
    omega

theorem source_iff (g : Graph b n) (u : Fin (n+1)) :
    (∀ v, ¬edge g v u) ↔ u = Fin.last n := by
  have hz : (Fin.last n).val = n := rfl
  constructor
  · intro h
    by_contra he
    let v : Fin (n+1) := ⟨u.val+1,by omega⟩
    exact h v (first_edge g (first_iff.mpr rfl))
  · rintro rfl v hv
    have := edge_lt hv
    omega

/-- By the time depth-first recursion returns from the first child,
the target of every other slot was already visited. -/
theorem other_visited (g : Graph b n) (i : Fin n) (j : Fin b) :
    Relation.ReflTransGen first (child g i 0) (child g i j.succ) := by
  rw [child_first,Relation.reflTransGen_iff_eq_or_transGen,first_path]
  have : child g i j.succ < i.succ := edge_lt ⟨i,j.succ,rfl,rfl⟩
  exact (le_iff_eq_or_lt.mp (show child g i j.succ ≤ i.castSucc from Nat.le_of_lt_succ this))

end
end FirstBatch.IV.Chain
