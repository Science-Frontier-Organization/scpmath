import FirstBatch.II.Grid

/-!
# The selection rule of §1.1, inside the actual synchronous chart

Rows and columns are numbered from zero. A head is a separate edge even
when the selected cell is the first cell of that row.
-/

namespace FirstBatch.II.Illustration

abbrev Partition := Blocks ℕ

/-- As in the underlying chart, a node labelled i has i+1 columns. -/
abbrev blocks (t : Partition) := Blocks.build (fun i => (seeds i).blockL) t
abbrev heads (t : Partition) := (blocks t).P
abbrev cells (t : Partition) := (blocks t).S
abbrev net (t : Partition) := (heads t).series (cells t)
abbrev h (t : Partition) := (heads t).cap
abbrev shortest (t : Partition) := (cells t).cap
abbrev k (t : Partition) := (net t).cap

theorem h_eq (t : Partition) : h t = t.sum (fun _ => 1) :=
  Blocks.build_par (fun i => (seeds i).blockL) t

theorem shortest_eq (t : Partition) : shortest t = t.least (fun i => i+1) :=
  Blocks.build_ser (fun i => (seeds i).blockL) t

theorem k_eq (t : Partition) :
    k t = min (t.sum (fun _ => 1)) (t.least (fun i => i+1)) := by
  change min (h t) (shortest t) = _
  rw [h_eq,shortest_eq]

def width : Partition → ℕ → ℕ
  | .last i, 0 => i+1
  | .last _, _+1 => 0
  | .cons i _, 0 => i+1
  | .cons _ t, a+1 => width t a

def headRow : (t : Partition) → (heads t).Edge → ℕ
  | .last _, _ => 0
  | .cons _ t, e => Sum.elim (fun _ => 0) (fun f => headRow t f + 1) e

def row : (t : Partition) → (cells t).Edge → ℕ
  | .last _, _ => 0
  | .cons _ t, e => Sum.elim (fun _ => 0) (fun f => row t f + 1) e

def col : (t : Partition) → (cells t).Edge → ℕ
  | .last i, e => (show Fin (i+1) from e).val
  | .cons i t, e => Sum.elim (fun f : Fin (i+1) => f.val) (col t) e

theorem width_bounds (t : Partition) (a : ℕ) (ha : a < h t) :
    shortest t ≤ width t a := by
  induction t generalizing a with
  | last i =>
    change a < 1 at ha
    rw [show a = 0 by omega]
    exact le_rfl
  | cons i t ih =>
    change a < 1 + h t at ha
    change min (i+1) (shortest t) ≤ _
    cases a with
    | zero => exact Nat.min_le_left ..
    | succ a => exact (Nat.min_le_right ..).trans (ih a (by omega))

theorem head_injective (t : Partition) : Function.Injective (headRow t) := by
  induction t with
  | last i =>
    exact fun e f _ => Subsingleton.elim (α := Fin 1) e f
  | cons i t ih =>
    intro e f
    change Fin 1 ⊕ (heads t).Edge at e f
    cases e <;> cases f <;> simp only [headRow,Sum.elim_inl,Sum.elim_inr]
    · exact fun _ => congrArg Sum.inl (Subsingleton.elim ..)
    · simp
    · simp
    · exact fun h => congrArg Sum.inr (ih (Nat.succ.inj h))

theorem cell_injective (t : Partition) {e f : (cells t).Edge}
    (hr : row t e = row t f) (hc : col t e = col t f) : e = f := by
  induction t with
  | last i => exact Fin.ext hc
  | cons i t ih =>
    change Fin (i+1) ⊕ (cells t).Edge at e f
    cases e <;> cases f <;> simp only [row,col,Sum.elim_inl,Sum.elim_inr] at hr hc
    · exact congrArg Sum.inl (Fin.ext hc)
    · simp at hr
    · simp at hr
    · exact congrArg Sum.inr (ih (Nat.succ.inj hr) hc)

theorem cell_exists (t : Partition) (a b : ℕ) (ha : a < h t) (hb : b < width t a) :
    ∃! e : (cells t).Edge, row t e = a ∧ col t e = b := by
  have hex : ∃ e : (cells t).Edge, row t e = a ∧ col t e = b := by
    induction t generalizing a with
    | last i =>
      change a < 1 at ha
      have he : a = 0 := by omega
      subst a
      exact ⟨(⟨b,hb⟩ : Fin (i+1)),rfl,rfl⟩
    | cons i t ih =>
      change a < 1 + h t at ha
      cases a with
      | zero => exact ⟨Sum.inl (⟨b,hb⟩ : Fin (i+1)),rfl,rfl⟩
      | succ a =>
        obtain ⟨e,hr,hc⟩ := ih a (by omega) hb
        exact ⟨Sum.inr e,congrArg Nat.succ hr,hc⟩
  obtain ⟨e,hr,hc⟩ := hex
  exact ⟨e,⟨hr,hc⟩,fun f hf => cell_injective t (hf.1.trans hr.symm) (hf.2.trans hc.symm)⟩

theorem head_cut (t : Partition) (j : Fin (h t)) : headRow t ((heads t).cut j) = j.val := by
  induction t with
  | last i =>
    change Fin 1 at j
    change 0 = j.val
    omega
  | cons i t ih =>
    change Fin (1+h t) at j
    change headRow (.cons i t) (Fin.addCases (motive := fun _ => Fin 1 ⊕ (heads t).Edge)
      (fun l : Fin 1 => Sum.inl l) (fun r => Sum.inr ((heads t).cut r)) j) = _
    refine Fin.addCases (fun l => ?_) (fun r => ?_) j
    · rw [Fin.addCases_left]
      change 0 = l.val
      omega
    · rw [Fin.addCases_right]
      change headRow t ((heads t).cut r) + 1 = 1 + r.val
      rw [ih,Nat.add_comm]

theorem head_exists (t : Partition) (a : ℕ) (ha : a < h t) :
    ∃! e : (heads t).Edge, headRow t e = a :=
  ⟨(heads t).cut ⟨a,ha⟩,head_cut t ⟨a,ha⟩,
    fun _ he => head_injective t (he.trans (head_cut t ⟨a,ha⟩).symm)⟩

end FirstBatch.II.Illustration
