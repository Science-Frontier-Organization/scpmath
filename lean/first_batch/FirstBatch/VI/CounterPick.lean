import FirstBatch.VI.CounterTerm

/-! # VI. Producing exactly a bounded nondeterministic word

Stop early by clearing the remaining allowance, or consume one unit.
The only nondeterministic instruction is a binary choice. -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

open Function

def pickStep (i j : ℕ) : Code := .pick (clear j) (.seq (.dec j) (.inc i))

def pickUpTo (i j : ℕ) : Code := .loop j (pickStep i j)

theorem pick_forward (ij : i ≠ j) (r : R) (ha : a ≤ r j) (hk : r i+a < k) :
    Exec k x (pickUpTo i j) r (update (update r j 0) i (r i+a)) [] := by
  induction a generalizing r with
  | zero =>
    have he : update (update r j 0) i (r i+0) = update r j 0 := by
      rw [Nat.add_zero,update_comm ij.symm,update_eq_self]
    rw [he]
    by_cases h : r j=0
    · have hf : update r j 0 = r := by simpa only [h] using update_eq_self j r
      rw [hf]
      exact .stop h
    exact .step h (.left (exec_clear ..)) (.stop (update_self ..))
  | succ a ih =>
    have p := Exec.inc (k:=k) (x:=x) (update r j (r j - 1)) i (by rw [update_of_ne ij]; omega)
    rw [update_of_ne ij] at p
    have q := ih (update (update r j (r j-1)) i (r i+1))
      (by rw [update_of_ne ij.symm,update_self]; omega) (by rw [update_self]; omega)
    rw [update_self,update_comm ij,update_idem,update_idem,
      show r i + 1 + a = r i + (a+1) by omega] at q
    exact .step (by omega) (.right ((Exec.dec ..).before p)) q

theorem pick_back (ij : i ≠ j) (p : Exec k x (pickUpTo i j) r s t) :
    ∃ a, a ≤ r j ∧ t=[] ∧ s = update (update r j 0) i (r i+a) := by
  generalize e : r j=m at *
  induction m generalizing r t with
  | zero =>
    cases p with
    | stop h =>
      refine ⟨0,Nat.le_refl _,rfl,?_⟩
      have he : update s j 0 = s := by simpa only [h] using update_eq_self j s
      rw [he,Nat.add_zero,update_eq_self]
    | step h => exact (h e).elim
  | succ m ih =>
    cases p with
    | stop h => omega
    | step _ d f =>
      cases d with
      | left h =>
        obtain ⟨rfl,rfl⟩ := h.unique (det_clear _) (exec_clear r j)
        cases f with
        | stop =>
          refine ⟨0,Nat.zero_le _,rfl,?_⟩
          rw [Nat.add_zero,update_comm ij.symm,update_eq_self]
        | step hn => exact (hn (update_self ..)).elim
      | right h =>
        cases h with
        | seq h g =>
          cases h
          cases g
          rw [update_of_ne ij] at f
          obtain ⟨a,ha,rfl,he⟩ := ih f (by rw [update_of_ne ij.symm,update_self]; omega)
          rw [update_self,update_comm ij,update_idem,update_idem,
            show r i+1+a = r i+(a+1) by omega] at he
          exact ⟨a+1,by omega,rfl,he⟩

end FirstBatch.VI.Counter
