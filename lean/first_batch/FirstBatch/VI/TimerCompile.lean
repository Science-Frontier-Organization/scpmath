import FirstBatch.VI.TimerReplay

/-!
# Uniform compilation with a private, polynomially bounded loop clock

One counter is incremented on every loop iteration, including iterations
of nested loops. Its index exceeds all registers in the untimed code.
The transformed code works for every larger capacity as well.
-/
namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

theorem compile_timed (P : Program) :
    ∃ (c : Code) (z d : ℕ), Sweep.width c < z ∧ 1 < z ∧ (P.guesses=0 → c.det=true) ∧
      ∀ {n} (x : Tape n) (t : List (Fin n)) (k : ℕ), (n+2)^d ≤ k →
        (Accept (timed z c) k x t → Success P x t) ∧
        (Success P x t → ∃ u, Accept (timed z c) k x u ∧ u.Sublist t ∧ cost u ≤ cost t) := by
  obtain ⟨c,d,det,code⟩ := Counter.compile P
  let z := Sweep.width c + 2
  have hz : Sweep.width c < z := by unfold z;omega
  have out : 1 < z := by unfold z;omega
  have hp := Poly.pow (d+1)
  obtain ⟨e,he⟩ := (hp.add (Timer.price_poly hp z c)).add (Poly.konst 1)
  refine ⟨c,z,e,hz,out,det,?_⟩
  intro n x t K hK
  let k := (n+2)^(d+1)
  have h : k + Timer.price k z c + 1 ≤ K := Nat.le_trans (he n) hK
  have lower : (n+2)^d ≤ k :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
  have large : n+2 ≤ k := by
    have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ d+1 by omega)
    rw [Nat.pow_one] at h
    exact h
  constructor
  · exact fun q => (code x t K (by omega)).mpr (Timer.sound hz out q)
  · exact fun p => Timer.complete (k:=k) (by omega) (by omega) (by omega) hz out (by omega)
      ((code x t k lower).mp p)

#print axioms compile_timed
#print axioms timed_det
end FirstBatch.VI.Counter
