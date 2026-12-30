import FirstBatch.VI.TimerPool

/-! # Erasing the extra register from every successful timed execution -/
namespace FirstBatch.VI.Counter.Timer
open Phase7B Phase7B.Uniform Phase7B.Probe FirstBatch.VI.Sweep
open Function
variable {k K z n i j m l : ℕ} {x : Tape n} {r s u a b : R}
  {t w : List (Fin n)} {c d : Code}

lemma store_agree (f : Frame z a r) (i m : ℕ) :
    Frame z (update a i m) (update r i m) := by
  intro j h
  by_cases e : j=i
  · subst j
    rw [update_self,update_self]
  rw [update_of_ne e,update_of_ne e,f j h]

def Projects (k z : ℕ) (x : Tape n) (c : Code) : Prop :=
  ∀ {r s t}, Exec k x (timed z c) r s t →
    ∀ {a}, Frame z a r → ∃ b, Exec k x c a b t ∧ Frame z b s

lemma projects_loop (hi : i < z) (h : Projects k z x c) : Projects k z x (.loop i c) := by
  intro r s t e
  refine Exec.loop_induction (i:=i) (c:=.seq (.inc z) (timed z c))
    (fun r s t => ∀ {a}, Frame z a r → ∃ b, Exec k x (.loop i c) a b t ∧ Frame z b s)
    ?_ ?_ e
  · intro r zero a f
    exact ⟨a,.stop ((f i hi).symm.trans zero),f⟩
  intro r s u t w ne body tail a f
  obtain ⟨v,t',u',inc,p,rfl⟩ := body.parts
  cases inc
  obtain ⟨b,e,g⟩ := h p (f.trans (Frame.write _ (Nat.le_refl _) _))
  obtain ⟨d,q,j⟩ := tail g
  exact ⟨d,.step (by rw [← f i hi];exact ne) e q,j⟩

theorem projects (hz : width c < z) : Projects k z x c := by
  induction c with
  | skip =>
    intro r s t p a f
    cases p
    exact ⟨_,.skip _,f⟩
  | inc i =>
    intro r s t p a f
    cases p with
    | inc _ _ e =>
      rw [f i hz] at e ⊢
      exact ⟨_,.inc _ _ e,store_agree f _ _⟩
  | dec i =>
    intro r s t p a f
    cases p
    rw [f i hz]
    exact ⟨_,.dec _ _,store_agree f _ _⟩
  | query i =>
    intro r s t p a f
    cases p
    rw [f i hz]
    exact ⟨_,.query _ _,store_agree f _ _⟩
  | seq c d hc hd =>
    rw [width] at hz
    intro r s t p a f
    cases p with
    | seq u v =>
      obtain ⟨b,e,g⟩ := hc (by omega) u f
      obtain ⟨w,h,j⟩ := hd (by omega) v g
      exact ⟨w,.seq e h,j⟩
  | cond i c d hc hd =>
    rw [width] at hz
    intro r s t p a f
    have he := f i (by omega)
    cases p with
    | zero h u =>
      obtain ⟨b,e,g⟩ := hc (by omega) u f
      exact ⟨b,.zero (he.symm.trans h) e,g⟩
    | pos h u =>
      obtain ⟨b,e,g⟩ := hd (by omega) u f
      exact ⟨b,.pos (by rw [←he];exact h) e,g⟩
  | loop i c hc =>
    rw [width] at hz
    exact projects_loop (by omega) (hc (by omega))
  | pick c d hc hd =>
    rw [width] at hz
    intro r s t p a f
    cases p with
    | left u =>
      obtain ⟨b,e,g⟩ := hc (by omega) u f
      exact ⟨b,.left e,g⟩
    | right u =>
      obtain ⟨b,e,g⟩ := hd (by omega) u f
      exact ⟨b,.right e,g⟩

theorem sound (hz : width c < z) (out : 1 < z) (p : Accept (timed z c) k x t) :
    Accept c k x t := by
  obtain ⟨r,e,h⟩ := p
  obtain ⟨s,u,f⟩ := projects hz e (Frame.refl _ z)
  exact ⟨s,u,by rw [← f 1 out]; exact h⟩

end FirstBatch.VI.Counter.Timer
