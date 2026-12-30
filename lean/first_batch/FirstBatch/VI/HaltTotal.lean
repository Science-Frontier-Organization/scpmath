import FirstBatch.VI.HaltRank
import FirstBatch.VI.HaltReplay

/-! # Uniform halting with a polynomial bound on all real machine steps -/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P T : Program}

def stepBound (P T : Program) (n : ℕ) := stride T n * (P.cap n + T.cap n + 1)

lemma stepBound_poly (P T : Program) : Poly (stepBound P T) :=
  (T.C.small.add (Poly.konst 2)).mul (((cap_poly P).add (cap_poly T)).add (Poly.konst 1))

lemma rank_bound (P T : Program) (s : T.State n) :
    rank P T s ≤ stepBound P T n := by
  unfold stepBound
  cases s with
  | inl q =>
    have := remaining_bound P n q.val
    have := q.isLt
    rw [rank,level]
    split
    · exact Nat.zero_le _
    exact Nat.mul_le_mul_left _ (by omega)
  | inr z =>
    obtain ⟨q,v,j,a⟩ := z
    have := remaining_bound P n q.val
    have := q.isLt
    rw [rank]
    have step := Nat.mul_le_mul_left (stride T n)
      (show remaining P n q.val + 1 ≤ P.cap n + T.cap n + 1 by omega)
    apply Nat.le_trans _ step
    rw [Nat.mul_succ]
    unfold stride
    omega

theorem Compiled.total (c : Compiled P T) : AlwaysHalts T := by
  obtain ⟨d,hd⟩ := stepBound_poly P T
  refine ⟨d,fun {n} x => ⟨terminal_iff T x,?_,?_⟩⟩
  · intro k s u p
    have b := finite_rank c.decreases p
    exact Nat.le_trans (by omega : k ≤ rank P T s) (Nat.le_trans (rank_bound P T s) (hd n))
  · intro f h
    obtain ⟨k,hk,t⟩ := hits_terminal c.decreases f h
    exact ⟨k,Nat.le_trans hk (Nat.le_trans (rank_bound P T _) (hd n)),t⟩

/-- An explicit bound for a branch starting at the initial configuration. -/
theorem Compiled.initial_bound (c : Compiled P T) {k : ℕ} {s : T.State n}
    (p : Steps T x k (T.system n).initial s) : k ≤ stride T n * (P.cap n+1) := by
  have b := finite_rank c.decreases p
  exact Nat.le_trans (Nat.le_add_right _ _) b

end FirstBatch.VI.Halt
