import FirstBatch.II.Illustration

/-! # The summary sent for a fixed partition in §1.1 -/

namespace FirstBatch.II.Illustration

/-- The leftmost shortest block. -/
def firstSmall : Partition → ℕ
  | .last _ => 0
  | .cons i t => if i+1 ≤ shortest t then 0 else firstSmall t + 1

theorem firstSmall_spec (t : Partition) :
    firstSmall t < h t ∧ width t (firstSmall t) = shortest t ∧
      ∀ a < firstSmall t, shortest t < width t a := by
  induction t with
  | last i => exact ⟨Nat.zero_lt_one,rfl,fun _ ha => (Nat.not_lt_zero _ ha).elim⟩
  | cons i t ih =>
    change firstSmall _ < 1+h t ∧ width _ _ = min (i+1) (shortest t) ∧
      ∀ a < firstSmall _, min (i+1) (shortest t) < width _ a
    rw [firstSmall]
    split
    next he =>
      rw [min_eq_left he]
      exact ⟨by omega,rfl,fun _ ha => (Nat.not_lt_zero _ ha).elim⟩
    next he =>
      have hh : shortest t < i+1 := by omega
      rw [min_eq_right hh.le]
      refine ⟨by have := ih.1; omega,ih.2.1,?_⟩
      intro a ha
      cases a with
      | zero => exact hh
      | succ a => exact ih.2.2 a (by omega)

theorem shortest_cut (t : Partition) (j : Fin (shortest t)) :
    row t ((cells t).cut j) = firstSmall t ∧ col t ((cells t).cut j) = j.val := by
  induction t with
  | last i => exact ⟨rfl,rfl⟩
  | cons i t ih =>
    change Fin (min (i+1) (shortest t)) at j
    let c : Fin (i+1) ⊕ (cells t).Edge :=
      if h : i+1 ≤ shortest t then Sum.inl (j.castLE (Nat.min_le_left _ _))
      else Sum.inr ((cells t).cut (j.castLE (Nat.min_le_right _ _)))
    change row (.cons i t) c = firstSmall (.cons i t) ∧ col (.cons i t) c = j.val
    rw [firstSmall]
    by_cases he : i+1 ≤ shortest t
    · simp only [c,if_pos he,dif_pos he,row,col,Sum.elim_inl]
      exact ⟨trivial,rfl⟩
    · have hh := ih (j.castLE (Nat.min_le_right _ _))
      simp only [c,if_neg he,dif_neg he,row,col,Sum.elim_inr]
      exact ⟨congrArg Nat.succ hh.1,hh.2⟩

/-- The single fixed tie order is all heads, then each block from the left.
The cut index is exactly the head index or the within-block cell index. -/
theorem summary_rule (t : Partition) :
    (h t ≤ shortest t → ∀ j : Fin (k t),
      ∃ e, (net t).cut j = Sum.inl e ∧ headRow t e = j.val) ∧
    (shortest t < h t → ∀ j : Fin (k t),
      ∃ e, (net t).cut j = Sum.inr e ∧ row t e = firstSmall t ∧ col t e = j.val) := by
  constructor
  · intro he j
    have hp := head_cut t (j.castLE (Nat.min_le_left _ _))
    refine ⟨_,?_,hp⟩
    change (if h : h t ≤ shortest t then
      Sum.inl ((heads t).cut (j.castLE (Nat.min_le_left _ _)))
      else Sum.inr ((cells t).cut (j.castLE (Nat.min_le_right _ _)))) = _
    exact dif_pos he
  · intro he j
    have hp := shortest_cut t (j.castLE (Nat.min_le_right _ _))
    refine ⟨_,?_,hp⟩
    change (if h : h t ≤ shortest t then
      Sum.inl ((heads t).cut (j.castLE (Nat.min_le_left _ _)))
      else Sum.inr ((cells t).cut (j.castLE (Nat.min_le_right _ _)))) = _
    exact dif_neg (Nat.not_le.mpr he)

theorem square_summary (t : Partition) :
    ∃ (send : (net t).Paint → Bits (k t)) (ask : (net t).Path → Fin (k t)),
      (∀ c p b, (net t).Mono c p b → send c (ask p) = b) ∧
      (h t ≤ shortest t → ∀ j : Fin (k t),
        ∃ e, headRow t e = j.val ∧ ∀ c, send c j = c (Sum.inl e)) ∧
      (shortest t < h t → ∀ j : Fin (k t),
        ∃ e, row t e = firstSmall t ∧ col t e = j.val ∧
          ∀ c, send c j = c (Sum.inr e)) := by
  refine ⟨(net t).readCut,(net t).pick,(net t).readCut_correct,?_,?_⟩
  · intro he j
    obtain ⟨e,heq,hr⟩ := (summary_rule t).1 he j
    exact ⟨e,hr,fun c => congrArg c heq⟩
  · intro he j
    obtain ⟨e,heq,hr,hc⟩ := (summary_rule t).2 he j
    exact ⟨e,hr,hc,fun c => congrArg c heq⟩

end FirstBatch.II.Illustration
