import FirstBatch.VI.HaltCompile

/-!
# Halting of arbitrary branches, including unsuccessful and unfinished ones

The step relation uses the real machine semantics and fixes only the input.
There is no assumption of extendability to an accepting computation.
-/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P T : Program}

def Advance (P : Program) (x : Tape n) (s u : P.State n) : Prop :=
  (P.system n).internal s u ∨ ∃ i, (P.system n).query s i (x i) u

def Terminal (P : Program) (s : P.State n) : Prop :=
  s = .inl (P.yesState n) ∨ s = .inl (P.noState n)

inductive Steps (P : Program) (x : Tape n) : ℕ → P.State n → P.State n → Prop
  | nil (s) : Steps P x 0 s s
  | cons {k s t u} : Advance P x s t → Steps P x k t u → Steps P x (k+1) s u

def AlwaysHalts (P : Program) : Prop :=
  ∃ d : ℕ, ∀ {n} (x : Tape n),
    (∀ s, (¬ ∃ u, Advance P x s u) ↔ Terminal P s) ∧
    (∀ {k s u}, Steps P x k s u → k ≤ (n+2)^d) ∧
    (∀ f : ℕ → P.State n, (∀ k, Terminal P (f k) ∨ Advance P x (f k) (f (k+1))) →
      ∃ j ≤ (n+2)^d, Terminal P (f j))

lemma terminal_iff (P : Program) (x : Tape n) (s : P.State n) :
    (¬ ∃ u, Advance P x s u) ↔ Terminal P s := by
  constructor
  · intro h
    cases s with
    | inl q =>
      by_cases h1 : q.val = 1
      · exact Or.inl (congrArg Sum.inl (Fin.ext h1))
      by_cases h2 : q.val = 2
      · exact Or.inr (congrArg Sum.inl (Fin.ext h2))
      let v : P.V n := ⟨0,Nat.pow_pos (Nat.succ_pos _)⟩
      exact (h ⟨.inr (q,v,P.pc0 n,P.C.init),Or.inl ⟨⟨h1,h2⟩,v,rfl⟩⟩).elim
    | inr z =>
      obtain ⟨q,v,j,a⟩ := z
      exfalso
      apply h
      cases e : (P.code n q v)[j.val]? with
      | none => exact ⟨.inl (P.next n q v (P.C.out a)),Or.inl
          (by simp only [Program.system,Program.silent,e])⟩
      | some k =>
        cases k with
        | localOp f => exact ⟨.inr (q,v,P.inc n j,f a),Or.inl
            (by simp only [Program.system,Program.silent,e])⟩
        | query i f => exact ⟨.inr (q,v,P.inc n j,f (x i) a),Or.inr ⟨i,
            by simp [Program.system,Program.probe,e]⟩⟩
  · rintro (rfl|rfl) ⟨u,e⟩ <;>
      simp [Advance,Program.system,Program.silent,Program.probe,
        Program.yesState,Program.noState,Program.active] at e

lemma not_infinite (h : AlwaysHalts P) (x : Tape n) (f : ℕ → P.State n) :
    ¬ ∀ k, Advance P x (f k) (f (k+1)) := by
  obtain ⟨_,hd⟩ := h
  intro p
  obtain ⟨k,_,t⟩ := (hd x).2.2 f (fun k => Or.inr (p k))
  exact ((hd x).1 _).mpr t ⟨_,p k⟩

lemma finite_rank {r : P.State n → ℕ}
    (desc : ∀ {s u}, Advance P x s u → r u < r s)
    {k : ℕ} {s u : P.State n} (p : Steps P x k s u) : k + r u ≤ r s := by
  induction p with
  | nil => omega
  | cons e _ ih => have := desc e; omega

lemma hits_terminal {r : P.State n → ℕ}
    (desc : ∀ {s u}, Advance P x s u → r u < r s)
    (f : ℕ → P.State n) (p : ∀ k, Terminal P (f k) ∨ Advance P x (f k) (f (k+1))) :
    ∃ k ≤ r (f 0), Terminal P (f k) := by
  suffices ∀ j b, r (f j) ≤ b → ∃ k ≤ j+b, Terminal P (f k) by
    simpa using this 0 _ (Nat.le_refl _)
  intro j b
  induction b generalizing j with
  | zero =>
    intro h
    rcases p j with t|e
    · exact ⟨j,Nat.le_refl _,t⟩
    have := desc e
    omega
  | succ b ih =>
    intro h
    rcases p j with t|e
    · exact ⟨j,Nat.le_add_right _ _,t⟩
    have := desc e
    obtain ⟨k,hk,t⟩ := ih (j+1) (by omega)
    exact ⟨k,by omega,t⟩

end FirstBatch.VI.Halt
