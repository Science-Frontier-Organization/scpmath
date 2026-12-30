import FirstBatch.II.Illustration

/-!
# The common indexing cube (§1.1)

For each j below the minimum, the actual packing reads head j and cell
j of every row. The same queries work on the entire cube of assignments.
The only nonzero edge labels come from copying the assigned bits.
-/

namespace FirstBatch.II.Illustration

theorem head_pack (t : Partition) (j : Fin (h t)) (e : (heads t).Edge) :
    (heads t).Uses ((heads t).pack j) e ↔ headRow t e = j.val := by
  induction t with
  | last i =>
    change Fin 1 at j e
    change j = e ↔ 0 = j.val
    exact iff_of_true (Subsingleton.elim ..) (by omega)
  | cons i t ih =>
    change Fin (1+h t) at j
    change Fin 1 ⊕ (heads t).Edge at e
    change Net.parUses (Net.bundle 1 (by decide)) (heads t)
      (Fin.addCases (motive := fun _ => Fin 1 ⊕ (heads t).Path)
        (fun l : Fin 1 => Sum.inl l) (fun r => Sum.inr ((heads t).pack r)) j) e ↔ _
    refine Fin.addCases (fun l => ?_) (fun r => ?_) j
    · rw [Fin.addCases_left]
      cases e with
      | inl u =>
        change l = u ↔ 0 = l.val
        exact iff_of_true (Subsingleton.elim ..) (by omega)
      | inr u =>
        change False ↔ headRow t u + 1 = l.val
        rw [false_iff]
        omega
    · rw [Fin.addCases_right]
      cases e with
      | inl u =>
        change False ↔ 0 = 1 + r.val
        rw [false_iff]
        omega
      | inr u =>
        change (heads t).Uses ((heads t).pack r) u ↔ headRow t u + 1 = 1 + r.val
        rw [ih]
        omega

theorem cell_pack (t : Partition) (j : Fin (shortest t)) (e : (cells t).Edge) :
    (cells t).Uses ((cells t).pack j) e ↔ col t e = j.val := by
  induction t with
  | last i =>
    change Fin (i+1) at e j
    change j = e ↔ e.val = j.val
    exact (eq_comm.trans Fin.ext_iff)
  | cons i t ih =>
    change Fin (min (i+1) (shortest t)) at j
    change Fin (i+1) ⊕ (cells t).Edge at e
    cases e with
    | inl u =>
      change j.castLE (Nat.min_le_left (i+1) (shortest t)) = u ↔ u.val = j.val
      exact eq_comm.trans Fin.ext_iff
    | inr u => exact ih (j.castLE (Nat.min_le_right (i+1) (shortest t))) u

/-- The bit stored at an edge is indexed by its row for heads and its
column for cells, regardless of the number of blocks. -/
def index (t : Partition) : (net t).Edge → ℕ :=
  Sum.elim (headRow t) (col t)

theorem uses_iff (t : Partition) (j : Fin (k t)) (e : (net t).Edge) :
    (net t).Uses ((net t).pack j) e ↔ index t e = j.val := by
  change (heads t).Edge ⊕ (cells t).Edge at e
  cases e with
  | inl u => exact head_pack t (j.castLE (Nat.min_le_left _ _)) u
  | inr u => exact cell_pack t (j.castLE (Nat.min_le_right _ _)) u

theorem positions (t : Partition) (j : Fin (k t)) :
    (∃! e : (heads t).Edge, (net t).Uses ((net t).pack j) (Sum.inl e)) ∧
    (∀ e : (heads t).Edge, (net t).Uses ((net t).pack j) (Sum.inl e) ↔
      headRow t e = j.val) ∧
    (∀ a, a < h t → ∃! e : (cells t).Edge,
      row t e = a ∧ (net t).Uses ((net t).pack j) (Sum.inr e)) ∧
    (∀ e : (cells t).Edge, (net t).Uses ((net t).pack j) (Sum.inr e) ↔
      col t e = j.val) := by
  simp only [uses_iff,index,Sum.elim_inl,Sum.elim_inr,iff_self,and_true,true_and]
  refine ⟨head_exists t _ (j.isLt.trans_le (Nat.min_le_left ..)),fun _ => trivial,
    fun a ha => ?_,fun _ => trivial⟩
  exact cell_exists t a _ ha (j.isLt.trans_le ((Nat.min_le_right ..).trans (width_bounds t a ha)))

def assign (t : Partition) (z : Bits (k t)) : (net t).Paint :=
  fun e => if he : index t e < k t then z ⟨_,he⟩ else false

theorem copied (t : Partition) (z : Bits (k t)) (e : (net t).Edge)
    (j : Fin (k t)) (h : index t e = j.val) :
    assign t z e = z j := by
  have hb : index t e < k t := h.trans_lt j.isLt
  exact (dif_pos hb).trans (congrArg z (Fin.ext h))

theorem packed_answer (t : Partition) (z : Bits (k t)) (j : Fin (k t)) :
    (net t).Mono (assign t z) ((net t).pack j) (z j) :=
  fun e h => copied t z e j ((uses_iff t j e).mp h)

/-- The same maps are used for all assignments and all selected coordinates.
They give actual fixed-length words, not just descriptions of graph edges. -/
theorem square_words (t : Partition) :
    ∃ (x : Bits (k t) → Word square.X (square.width t))
      (y : Fin (k t) → Word square.Y (square.width t)),
      Function.Injective x ∧ Function.Injective y ∧
      (∀ z, (square.F t).paint (x z).val = assign t z) ∧
      (∀ j, (square.F t).trace (y j).val ((net t).pack j)) ∧
      ∀ z j b, square.task (square.width t) (x z) (y j) b ↔ z j = b := by
  let C := square.F t
  have left (z : Bits (k t)) : ∃ x : Word square.X (square.width t),
      C.left x.val ∧ C.paint x.val = assign t z := by
    obtain ⟨x,hx,he⟩ := C.ontoL (assign t z)
    exact ⟨⟨x,C.lenL _ hx⟩,hx,he⟩
  have right (j : Fin (k t)) : ∃ y : Word square.Y (square.width t),
      C.right y.val ∧ C.trace y.val ((net t).pack j) := by
    obtain ⟨y,hy,he⟩ := C.ontoR ((net t).pack j)
    exact ⟨⟨y,C.lenR _ hy⟩,hy,he⟩
  choose x hx using left
  choose y hy using right
  have hg (z j) : square.task (square.width t) (x z) (y j) (z j) := by
    refine ⟨t,⟨(hx z).1,(hy j).1⟩,(net t).pack j,(hy j).2,?_⟩
    change C.net.Mono (C.paint _) _ _
    rw [(hx z).2]
    exact packed_answer t z j
  have uniq := square.sep.functional (square.width t)
  refine ⟨x,y,?_,?_,fun z => (hx z).2,fun j => (hy j).2,?_⟩
  · intro z w he
    funext j
    exact uniq _ _ _ _ (hg z j) (he.symm ▸ hg w j)
  · intro i j he
    classical
    let z : Bits (k t) := fun a => decide (a = i)
    have eq := uniq _ _ _ _ (hg z i) (he.symm ▸ hg z j)
    simpa [z,eq_comm] using eq
  · intro z j b
    exact ⟨fun hb => uniq _ _ _ _ (hg z j) hb,fun he => he ▸ hg z j⟩

end FirstBatch.II.Illustration
