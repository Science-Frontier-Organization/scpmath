import FirstBatch.VI.HaltNoExtra
import FirstBatch.VI.Deterministic

/-!
# VI Remark 3.3(4). Totalization, for every fixed program

The same clocked program works simultaneously for every numerical budget.
No budget or trace information enters the syntax.
-/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P T : Program} {k : ℕ → ℕ} {f : Language}

theorem Compiled.language (c : Compiled P T) : T.language = P.language := by
  funext n x
  apply propext
  rw [Success.language,Success.language]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,c.sound h⟩
  rintro ⟨t,h⟩
  obtain ⟨u,p,_⟩ := c.complete h
  exact ⟨u,p⟩

theorem Compiled.witness (c : Compiled P T) (x : Tape n) (b : ℕ) :
    (∃ u, Success T x u ∧ cost u ≤ b) ↔ (∃ t, Success P x t ∧ cost t ≤ b) := by
  constructor
  · rintro ⟨u,h,r⟩
    exact ⟨u,c.sound h,r⟩
  rintro ⟨t,h,r⟩
  obtain ⟨u,p,_,l⟩ := c.complete h
  exact ⟨u,p,Nat.le_trans l r⟩

theorem Compiled.limited (c : Compiled P T) (k : ℕ → ℕ) :
    T.family.Limited k ↔ P.family.Limited k := by
  constructor
  · intro h n x a
    have e : T.language n x := c.language.symm ▸ (show P.language n x from a)
    exact (c.witness x _).mp (h n x e)
  · intro h n x a
    have e : P.language n x := c.language ▸ (show T.language n x from a)
    exact (c.witness x _).mpr (h n x e)

theorem Compiled.deterministic (c : Compiled P T) (d : P.guesses = 0) :
    T.guesses = 0 ∧ ∀ {n} (x : Tape n) t, Success T x t ↔ Success P x t := by
  refine ⟨c.guesses.trans d,fun {n} x t => ⟨c.sound,?_⟩⟩
  intro h
  obtain ⟨u,p,_⟩ := c.complete h
  rw [D.unique_trace d h (c.sound p)]
  exact p

/-- Remark 3.3(4), including actual transitions, incomplete traces and
arbitrary budgets. For a deterministic original even the exact set of
accepting traces is unchanged. -/
theorem totalize (P : Program) :
    ∃ T : Program, AlwaysHalts T ∧ T.guesses = P.guesses ∧ T.language = P.language ∧
      (∀ k, T.family.Limited k ↔ P.family.Limited k) ∧
      (∀ {n} (x : Tape n) t, Success T x t → Success P x t) ∧
      (∀ {n} (x : Tape n) t, Success P x t →
        ∃ u, Success T x u ∧ u.Sublist t ∧ cost u ≤ cost t) ∧
      (∀ {n} (x : Tape n) t, (free T n).Run x (T.system n).initial t →
        (free P n).Run x (P.system n).initial t) ∧
      (P.guesses = 0 → T.guesses = 0 ∧ ∀ {n} (x : Tape n) t, Success T x t ↔ Success P x t) ∧
      (Single P → Single T) := by
  obtain ⟨T,c⟩ := compile P
  exact ⟨T,c.total,c.guesses,c.language,c.limited,fun _ _ => c.sound,fun _ _ => c.complete,
    fun _ _ => c.no_extra,c.deterministic,c.single⟩

theorem limited_iff : Limited k f ↔
    ∃ T : Program, AlwaysHalts T ∧ T.family.Limited k ∧ T.language = f := by
  constructor
  · rintro ⟨P,b,rfl⟩
    obtain ⟨T,c⟩ := compile P
    exact ⟨T,c.total,(c.limited _).mpr b,c.language⟩
  · exact fun ⟨T,_,b,e⟩ => ⟨T,b,e⟩

theorem deterministic_iff : D k f ↔
    ∃ T : Program, AlwaysHalts T ∧ T.guesses = 0 ∧ T.family.Limited k ∧ T.language = f := by
  constructor
  · rintro ⟨P,d,b,rfl⟩
    obtain ⟨T,c⟩ := compile P
    exact ⟨T,c.total,c.guesses.trans d,(c.limited _).mpr b,c.language⟩
  · exact fun ⟨T,_,d,b,e⟩ => ⟨T,d,b,e⟩

#print axioms totalize
#print axioms deterministic_iff
end FirstBatch.VI.Halt
