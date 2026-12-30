import FirstBatch.VI.TimerSpend

/-! # Every accepting run has a replay fitting the polynomial clock -/
namespace FirstBatch.VI.Counter.Timer
open Phase7B Phase7B.Uniform Phase7B.Probe FirstBatch.VI.Sweep
open Function
variable {k K z n i j m l : ℕ} {x : Tape n} {r s u a b : R}
  {t w : List (Fin n)} {c d : Code}

lemma clock_read (hi : i < z) (a : R) (m : ℕ) : update a i m z ≤ a z + 0 := by
  rw [update_of_ne (by omega : z ≠ i)]
  exact Nat.le_refl _

theorem replays (hk : 1 < k) (hK : k ≤ K) (hz : width c < z) :
    Replays k K z x c := by
  induction c with
  | skip =>
    intro r s t p _ a f _
    cases p
    exact ⟨_,_,.skip _,f,.refl _,Nat.le_refl _⟩
  | inc i =>
    intro r s t p _ a f _
    cases p with
    | inc _ _ e =>
      refine ⟨update a i (r i + 1),[],?_,store_agree f _ _,.refl _,clock_read hz _ _⟩
      rw [← f i hz] at e ⊢
      exact .inc _ _ (Nat.lt_of_lt_of_le e hK)
  | dec i =>
    intro r s t p _ a f _
    cases p
    refine ⟨update a i (r i - 1),[],?_,store_agree f _ _,.refl _,clock_read hz _ _⟩
    rw [← f i hz]
    exact .dec _ _
  | query i =>
    intro r s t p _ a f _
    cases p
    refine ⟨update a i (bits x (r i)).toNat,ask n (r i),?_,store_agree f _ _,.refl _,
      clock_read hz _ _⟩
    rw [← f i hz]
    exact .query _ _
  | seq c d hc hd =>
    rw [width] at hz
    intro r s t p v
    cases p with
    | seq e g =>
      exact Replay.seq (hc (by omega) e v) (hd (by omega) g (preserve hk e (by omega) v))
  | cond i c d hc hd =>
    rw [width] at hz
    intro r s t p v
    rw [price]
    cases p with
    | zero h e =>
      refine Replay.wrap (hc (by omega) e v) (Nat.le_add_right _ _) ?_
      intro a b u f g
      exact .zero ((f i (by omega)).trans h) g
    | pos h e =>
      refine Replay.wrap (hd (by omega) e v) (Nat.le_add_left _ _) ?_
      intro a b u f g
      exact .pos (by rw [f i (by omega)]; exact h) g
  | loop i c hc =>
    rw [width] at hz
    exact replays_loop hk (by omega) (by omega) (hc (by omega))
  | pick c d hc hd =>
    rw [width] at hz
    intro r s t p v
    rw [price]
    cases p with
    | left e =>
      exact Replay.wrap (d:=.pick c d) (hc (by omega) e v) (Nat.le_add_right _ _) (fun _ g => .left g)
    | right e =>
      exact Replay.wrap (d:=.pick c d) (hd (by omega) e v) (Nat.le_add_left _ _) (fun _ g => .right g)

theorem complete (hk : 1 < k) (hn : n < k) (hK : k ≤ K) (hz : width c < z)
    (out : 1 < z) (room : price k z c < K) (p : Accept c k x t) :
    ∃ w, Accept (timed z c) K x w ∧ w.Sublist t ∧ cost w ≤ cost t := by
  obtain ⟨s,e,h⟩ := p
  have h0 : init n z = 0 := by simp [init,show z ≠ 0 by omega]
  obtain ⟨u,w,q,f,g,_⟩ := replays hk hK hz e (initial hn (by omega)) (Frame.refl _ _)
    (by rw [h0,Nat.zero_add];exact room)
  exact ⟨w,⟨u,q,by rw [f 1 out]; exact h⟩,g,Halt.cost_sublist g⟩

end FirstBatch.VI.Counter.Timer
