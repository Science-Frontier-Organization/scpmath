import FirstBatch.VI.Counter

/-! # VI. Exact traces and deterministic execution for finite counter code -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}

theorem Exec.unique (h : Exec k x c r s t) (hc : c.det = true)
    (h' : Exec k x c r u w) : s = u ∧ t = w := by
  induction h generalizing u w with
  | skip | inc | dec | query => cases h'; exact ⟨rfl,rfl⟩
  | seq _ _ ih₁ ih₂ =>
    rw [Code.det,Bool.and_eq_true] at hc
    cases h' with
    | seq p q =>
      obtain ⟨rfl,rfl⟩ := ih₁ hc.1 p
      obtain ⟨rfl,rfl⟩ := ih₂ hc.2 q
      exact ⟨rfl,rfl⟩
  | zero he _ ih =>
    rw [Code.det,Bool.and_eq_true] at hc
    cases h' with
    | zero _ p => exact ih hc.1 p
    | pos h _ => exact (h he).elim
  | pos he _ ih =>
    rw [Code.det,Bool.and_eq_true] at hc
    cases h' with
    | zero h _ => exact (he h).elim
    | pos _ p => exact ih hc.2 p
  | stop he =>
    cases h' with
    | stop => exact ⟨rfl,rfl⟩
    | step h _ _ => exact (h he).elim
  | step he _ _ ih₁ ih₂ =>
    cases h' with
    | stop h => exact (he h).elim
    | step _ p q =>
      obtain ⟨rfl,rfl⟩ := ih₁ hc p
      obtain ⟨rfl,rfl⟩ := ih₂ hc q
      exact ⟨rfl,rfl⟩
  | left | right => contradiction

theorem Exec.parts (h : Exec k x (.seq c d) r u w) :
    ∃ s t z, Exec k x c r s t ∧ Exec k x d s u z ∧ w = t ++ z := by
  cases h with
  | seq h₁ h₂ => exact ⟨_,_,_,h₁,h₂,rfl⟩

theorem Exec.before (h : Exec k x c r s []) (p : Exec k x d s u w) :
    Exec k x (.seq c d) r u w := h.seq p

theorem Exec.after (h : Exec k x c r s t) (p : Exec k x d s u []) :
    Exec k x (.seq c d) r u t := by simpa using h.seq p

theorem Exec.after_iff (h : Exec k x c r s []) (hc : c.det = true) :
    Exec k x (.seq c d) r u w ↔ Exec k x d s u w := by
  refine ⟨fun a => ?_, h.before⟩
  obtain ⟨_,_,_,p,q,rfl⟩ := a.parts
  obtain ⟨rfl,rfl⟩ := p.unique hc h
  exact q

/-- An invariant with a decreasing counter. No bound on the number of
silent steps inside an iteration is imposed by this rule. -/
theorem Exec.repeat (I : ℕ → R → Prop)
    (hstep : ∀ a r, I (a+1) r → ∃ s, Exec k x c r s [] ∧ I a s)
    (hidx : ∀ a r, I a r → r i = a) (hr : I m r) :
    ∃ s, Exec k x (.loop i c) r s [] ∧ I 0 s := by
  induction m generalizing r with
  | zero => exact ⟨r,.stop (hidx _ _ hr),hr⟩
  | succ m ih =>
    obtain ⟨s,hs,hi⟩ := hstep m r hr
    obtain ⟨u,hu,hf⟩ := ih hi
    exact ⟨u,.step (by rw [hidx _ _ hr]; exact Nat.succ_ne_zero _) hs hu,hf⟩

def Frame (i : ℕ) (r s : R) : Prop := ∀ j, j < i → s j = r j

lemma Frame.refl (r : R) (i : ℕ) : Frame i r r := fun _ _ => rfl

lemma Frame.mono (h : Frame i r s) (hj : j ≤ i) : Frame j r s :=
  fun _ hl => h _ (Nat.lt_of_lt_of_le hl hj)

lemma Frame.trans (h : Frame i r s) (h' : Frame i s u) : Frame i r u :=
  fun a ha => (h' a ha).trans (h a ha)

lemma Frame.write (r : R) (h : i ≤ j) (a : ℕ) : Frame i r (Function.update r j a) :=
  fun _ hl => Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hl h)) _ _

def Gives (k : ℕ) {n : ℕ} (x : Tape n) (c : Code) (r : R) (i a : ℕ) : Prop :=
  ∃ s, Exec k x c r s [] ∧ Frame i r s ∧ s i = a

end FirstBatch.VI.Counter
