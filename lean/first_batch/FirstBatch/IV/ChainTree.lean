import FirstBatch.IV.ChainGraph

/-! # Full tree expansion and its two vertex counts -/

open FirstBatch.IV.Checks Finset
open scoped Classical

namespace FirstBatch.IV.Chain

noncomputable section

/-- The first subtree is distinguished. The others form an ordered list
with exactly b entries and no distinctness condition. -/
inductive Tree (b : ℕ)
  | leaf : Tree b
  | node (first : Tree b) (other : Fin b → Tree b) : Tree b

variable {b n : ℕ}

def leaves : Tree b → ℕ
  | .leaf => 1
  | .node t ts => leaves t + ∑ j, leaves (ts j)

def branches : Tree b → ℕ
  | .leaf => 0
  | .node t ts => 1 + branches t + ∑ j, branches (ts j)

def expand (U : History b) : ℕ → Tree b
  | 0 => .leaf
  | i+1 => .node (expand U i) (fun j => expand U (U i j).val)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self _
  · exact (U _ _).isLt

def subtree (g : Graph b n) (u : Fin (n+1)) : Tree b :=
  expand (extend (forget g)) u.val

def decompress (g : Graph b n) := subtree g (Fin.last n)

@[simp] lemma subtree_zero (g : Graph b n) : subtree g 0 = .leaf := by
  change expand _ 0 = _
  rw [expand]

/-- Every arc in the ordered graph is expanded, even when two or more
arcs have the same target. -/
theorem subtree_row (g : Graph b n) (i : Fin n) :
    subtree g i.succ = .node (subtree g (child g i 0))
      (fun j => subtree g (child g i j.succ)) := by
  simp only [subtree,Fin.val_succ,child_first,Fin.coe_castSucc,child_other]
  rw [expand]
  simp only [extend,dif_pos i.isLt]

theorem expand_counts (U : History b) (m : ℕ) :
    leaves (expand U m) = adder U m ∧ branches (expand U m) = internal U m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [expand,leaves,branches,adder_zero,internal]; exact ⟨rfl,rfl⟩
    | succ m =>
      rw [expand,leaves,branches,adder_succ,internal]
      obtain ⟨hl,hi⟩ := ih m (Nat.lt_succ_self m)
      rw [hl,hi]
      exact ⟨congrArg _ (sum_congr rfl fun j _ => (ih _ (U m j).isLt).1),
        congrArg _ (sum_congr rfl fun j _ => (ih _ (U m j).isLt).2)⟩

theorem decompress_counts (g : Graph b n) :
    leaves (decompress g) = output (forget g) ∧
    branches (decompress g) = internal (extend (forget g)) n :=
  expand_counts _ _

theorem decompress_branches (hb : 0 < b) (g : Graph b n) :
    branches (decompress g) = (leaves (decompress g)-1)/b := by
  rw [(decompress_counts g).1,(decompress_counts g).2]
  exact internal_eq _ hb n

end
end FirstBatch.IV.Chain
