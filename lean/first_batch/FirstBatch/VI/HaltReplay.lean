import FirstBatch.VI.HaltCompile

/-! # Exact replay below the cap, and soundness of every accepting run -/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

namespace Compiled

variable {P T : Program} {i s m q : ℕ}

theorem forward (c : Compiled P T) (p : Goes (ordinary P) x i q t)
    (l : Linked P n s m q) (hs : s < T.cap n) (h : i ≤ m) (hm : m ≤ P.cap n) :
    Goes (ordinary T) x i s t := by
  induction p generalizing s m with
  | done =>
    rw [l.yes.mpr rfl]
    exact .done
  | @go i q v t _ a hv z ih =>
    have hpos : 0 < m := by omega
    have hq : (ordinary P).jump x q v < P.cap n :=
      z.bounded (Nat.lt_trans (by decide) (P.room n))
    rw [← c.reads (v:=v) l a hpos]
    apply Goes.go (v:=v) hs (l.active.mpr a) (by rw [c.choices]; exact hv)
    rw [c.jump l a, if_neg (Nat.ne_of_gt hpos),destination,if_pos hq]
    exact ih (linked hq _) (c.fits (by omega) hq) (by omega) (by omega)

theorem backward (c : Compiled P T) (p : Goes (ordinary T) x i s t)
    (l : Linked P n s m q) : Goes (ordinary P) x i q t ∧ i ≤ m := by
  induction p generalizing q m with
  | done =>
    rw [l.yes.mp rfl]
    exact ⟨.done,Nat.zero_le _⟩
  | @go i s v t _ a hv z ih =>
    have ha := l.active.mp a
    have e := c.jump (x:=x) (v:=v) l ha
    have hn : m ≠ 0 := by
      intro hm
      apply z.not_two
      rw [e,if_pos hm]
    rw [if_neg hn,destination] at e
    have hq : (ordinary P).jump x q v < P.cap n := by
      apply Classical.byContradiction
      intro hq
      apply z.not_two
      rw [e,if_neg hq]
    rw [if_pos hq] at e
    rw [e] at z ih
    obtain ⟨p,hi⟩ := ih (linked hq _)
    rw [c.reads l ha (by omega)]
    rw [c.choices] at hv
    exact ⟨.go l.small ha hv p,by omega⟩

theorem exact_clock (c : Compiled P T) (x : Tape n) (i : ℕ) (t : List (Fin n)) :
    Goes (ordinary T) x i 0 t ↔ Goes (ordinary P) x i 0 t ∧ i ≤ P.cap n := by
  exact ⟨fun p => c.backward p (start P n),fun ⟨p,hi⟩ =>
    c.forward p (start P n) (Nat.lt_trans (by decide) (T.room n)) hi (Nat.le_refl _)⟩

theorem sound (c : Compiled P T) (h : Success T x t) : Success P x t := by
  obtain ⟨i,p⟩ := (counted T x t).mp h
  exact (counted P x t).mpr ⟨i,((c.exact_clock x i t).mp p).1⟩

theorem complete (c : Compiled P T) (h : Success P x t) :
    ∃ u, Success T x u ∧ u.Sublist t ∧ cost u ≤ cost t := by
  obtain ⟨i,p⟩ := (counted P x t).mp h
  obtain ⟨j,u,hj,z,g,b⟩ := shorten p (Nat.lt_trans (by decide) (P.room n))
  exact ⟨u,(counted T x u).mpr ⟨j,(c.exact_clock x j u).mpr ⟨z,Nat.le_of_lt hj⟩⟩,g,b⟩

end Compiled
end FirstBatch.VI.Halt
