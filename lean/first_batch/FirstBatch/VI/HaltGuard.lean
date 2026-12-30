import FirstBatch.VI.HaltClock

/-! # Inserting a clock directly into arbitrary guards

We keep de Bruijn indices for nested folds, and mask *all* reads at
expiration. Both subguards of a Boolean connective may execute. Masking
just a top-level positive answer would therefore be insufficient.
-/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}


structure Mirrors (P : Program) (F G : Formula) : Prop where
  eval : ∀ {n} (x : Tape n) e, 0 < remaining P e.length e.here →
    G.eval x e = F.eval x (shadow P e)
  trace : ∀ e, 0 < remaining P e.length e.here →
    G.queries e.length e = F.queries e.length (shadow P e)
  zero : ∀ e, remaining P e.length e.here = 0 → G.queries e.length e = []

lemma concat_empty (n k : ℕ) : concat n (fun _ => []) k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [concat, ih]; rfl

theorem mirror (P : Program) (F : Formula) :
    ∃ G, Mirrors P F G ∧ (∀ a, F = .read a → ∃ t, G = .read t) := by
  induction F with
  | literal b =>
    exact ⟨.literal b,⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,by simp⟩
  | lt a b =>
    obtain ⟨u,hu⟩ := (well_shadow P).eval a
    obtain ⟨v,hv⟩ := (well_shadow P).eval b
    refine ⟨.lt u v,⟨?_,fun _ _ => rfl,fun _ _ => rfl⟩,by simp⟩
    intro n x e _
    simp only [Formula.eval,hu,hv]
  | read a =>
    obtain ⟨u,hu⟩ := ((num_remaining P).eq (Num.k 0)).pick len ((well_shadow P).eval a)
    refine ⟨.read u,⟨?_,?_,?_⟩,fun _ _ => ⟨u,rfl⟩⟩
    · intro n x e h
      simp only [Formula.eval,hu,if_neg (Nat.ne_of_gt h)]
    · intro e h
      simp only [Formula.queries,hu,if_neg (Nat.ne_of_gt h)]
    · intro e h
      simp only [Formula.queries,hu,if_pos h,no_ask]
  | both op a b i j =>
    obtain ⟨u,hu,_⟩ := i
    obtain ⟨v,hv,_⟩ := j
    refine ⟨.both op u v,⟨?_,?_,?_⟩,by simp⟩
    · intro n x e h
      simp only [Formula.eval,hu.eval x e h,hv.eval x e h]
    · intro e h
      simp only [Formula.queries,hu.trace e h,hv.trace e h]
    · intro e h
      simp only [Formula.queries,hu.zero e h,hv.zero e h,List.nil_append]
  | fold op z t f ih =>
    obtain ⟨u,hu,_⟩ := ih
    obtain ⟨v,hv⟩ := (well_shadow P).eval t
    refine ⟨.fold op z v u,⟨?_,?_,?_⟩,by simp⟩
    · intro n x e h
      have he : (fun i => u.eval x (e.push i)) =
          (fun i => f.eval x ((shadow P e).push i)) :=
        funext fun i => hu.eval x (e.push i) h
      simp only [Formula.eval,hv,he]
    · intro e h
      have he : (fun i => u.queries e.length (e.push i)) =
          (fun i => f.queries e.length ((shadow P e).push i)) :=
        funext fun i => hu.trace (e.push i) h
      simp only [Formula.queries,hv,he]
    · intro e h
      have he : (fun i => u.queries e.length (e.push i)) = (fun _ => []) :=
        funext fun i => hu.zero (e.push i) h
      simp only [Formula.queries,he,concat_empty]

end FirstBatch.VI.Halt
