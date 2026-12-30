import FirstBatch.VI.CounterRun

/-! # VI. A counter compiler for fixed random-access programs

One code and one exponent work for all input lengths and every larger
counter capacity. There is no bound on the length of a successful run.
The trace, including repeated occurrences of the same index, is exact. -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

theorem compile_single (P : Program) (h : Single P) :
    ∃ (c : Code) (d : ℕ), (P.guesses=0 → c.det=true) ∧
      ∀ {n} (x : Tape n) (t) (k : ℕ), (n+2)^d ≤ k →
        (Success P x t ↔ Accept c k x t) := by
  obtain ⟨A,hg⟩ := h
  obtain ⟨e,hb⟩ := Sim.room_poly P A
  exact ⟨Sim.write P A,e,fun h => Sim.det_write h A,
    fun x _ k hk => Sim.exact_trace (x:=x) (hb _ _ hk) hg⟩

theorem compile (P : Program) :
    ∃ (c : Code) (d : ℕ), (P.guesses=0 → c.det=true) ∧
      ∀ {n} (x : Tape n) (t) (k : ℕ), (n+2)^d ≤ k →
        (Success P x t ↔ Accept c k x t) := by
  obtain ⟨B,hB,hg,hx⟩ := single_probe P
  obtain ⟨c,d,hd,he⟩ := compile_single B hB
  exact ⟨c,d,fun h => hd (hg.trans h),fun x t k hk => (hx x t).symm.trans (he x t k hk)⟩

#print axioms compile
#print axioms exec_assign
#print axioms assign_exact
#print axioms Exec.unique

end FirstBatch.VI.Counter
