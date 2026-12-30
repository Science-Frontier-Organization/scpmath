import FirstBatch.VI.TimerPool

/-! # Local cycle erasure at a fixed loop head

All registers appearing in the compiled code are retained, including
scratch cells that a later iteration might read. Erasing a cycle
therefore preserves the entire final file, even for nested loops.
-/
namespace FirstBatch.VI.Counter.Timer
open Phase7B Phase7B.Uniform Phase7B.Probe FirstBatch.VI.Sweep
open Function
variable {k K z n i j m l : ℕ} {x : Tape n} {r s u a b : R}
  {t w : List (Fin n)} {c d : Code}

def iteration (k : ℕ) (x : Tape n) (i : ℕ) (c : Code) (r s : R)
    (t : List (Fin n)) : Prop := r i ≠ 0 ∧ Exec k x c r s t

def finish (i : ℕ) (s r : R) : Prop := r = s ∧ r i = 0

lemma reduce (p : Exec k x (.loop i c) r s t) :
    Halt.Reduced (finish i s) (iteration k x i c) r t := by
  refine Exec.loop_induction
    (fun r s t => Halt.Reduced (finish i s) (iteration k x i c) r t) ?_ ?_ p
  · exact fun _ h => .stop ⟨rfl,h⟩
  · exact fun _ _ _ _ _ h e q => Halt.Reduced.prepend ⟨h,e⟩ q

lemma within {vs : List R} (p : Halt.Simple (finish i s) (iteration k x i c) r vs t)
    (h : 1 < k) (hz : width c < z) (v : Valid k z r) :
    ∀ a ∈ vs, a ∈ pool k z := by
  induction p with
  | done =>
    intro a e
    obtain rfl := List.mem_singleton.mp e
    exact v.mem
  | step e _ _ ih =>
    intro a w
    rcases List.mem_cons.mp w with rfl|w
    · exact v.mem
    exact ih (preserve h e.2 hz v) _ w

theorem short (p : Exec k x (.loop i c) r s t) (h : 1 < k) (hz : width c < z)
    (v : Valid k z r) :
    ∃ vs u, Halt.Simple (finish i s) (iteration k x i c) r vs u ∧
      vs.length ≤ k^z ∧ u.Sublist t := by
  obtain ⟨vs,u,g,b⟩ := reduce p
  classical
  have a := Phase6B.Semantic.list_bound g.nodup (within g h hz v)
  rw [pool_length] at a
  exact ⟨vs,u,g,a,b⟩

/-- A conservative budget for increments of the new clock, with zero
charge for leaf commands. -/
def price (k z : ℕ) : Code → ℕ
  | .skip | .inc _ | .dec _ | .query _ => 0
  | .seq a b | .cond _ a b | .pick a b => price k z a + price k z b
  | .loop _ a => k^z * (price k z a + 1)

lemma poly_pow {f : ℕ → ℕ} (h : Poly f) (z : ℕ) : Poly (fun n => f n ^ z) := by
  induction z with
  | zero => simpa only [Nat.pow_zero] using Poly.konst 1
  | succ z ih => simpa only [Nat.pow_succ] using ih.mul h

theorem price_poly {f : ℕ → ℕ} (h : Poly f) (z : ℕ) (c : Code) :
    Poly (fun n => price (f n) z c) := by
  induction c with
  | skip | inc | dec | query => exact Poly.konst 0
  | seq _ _ a b | cond _ _ _ a b | pick _ _ a b => exact a.add b
  | loop _ _ a => exact (poly_pow h z).mul (a.add (Poly.konst 1))

end FirstBatch.VI.Counter.Timer
