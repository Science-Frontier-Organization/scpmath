import FirstBatch.II.Exact
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Corollary 4, ordinary and fractional graph parameters. -/

namespace FirstBatch.II
open Function Finset
variable {X Y C M : Type} {F : Task X Y} {k : ℕ}

noncomputable def chromatic (F : Task X Y) :=
  minCost (fun n => Coloring F (Fin n))

noncomputable def cliqueNumber (F : Task X Y) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => Clique F (Fin n)) (Nat.card X)

/-- Finite fractional coloring by arbitrarily indexed independent sets.
Repeated independent sets and sets of weight zero are allowed. -/
def Fractional (F : Task X Y) (total : ℝ) :=
  ∃ (C : Type) (_ : Fintype C) (w : C → ℝ) (take : X → C → Prop)
    (_ : ∀ x, DecidablePred (take x)),
      (∀ c, 0 ≤ w c) ∧
      (∀ c x y, take x c → take y c → ¬ Conflict F x y) ∧
      (∀ x, 1 ≤ ∑ c, if take x c then w c else 0) ∧
      (∑ c, w c) = total

noncomputable def fractionalChromatic (F : Task X Y) := sInf { t : ℝ | Fractional F t }

theorem Clique.reindex {D : Type} (h : Clique F C) (e : D ≃ C) : Clique F D := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f ∘ e,fun _ _ g => hf _ _ (fun h => g (e.injective h))⟩

theorem Coloring.reindex {D : Type} (h : Coloring F C) (e : C ≃ D) : Coloring F D := by
  obtain ⟨f,hf⟩ := h
  exact ⟨e ∘ f,fun _ _ g => fun h => hf _ _ g (e.injective h)⟩

theorem Clique.size_le [Finite X] (h : Clique F C) (g : Functional F) :
    Nat.card C ≤ Nat.card X := by
  obtain ⟨f,hf⟩ := h
  apply Nat.card_le_card_of_injective f
  intro i j e
  by_contra ne
  have he := hf i j ne
  rw [e] at he
  exact g.irrefl _ he

theorem Coloring.fractional [Fintype C] (h : Coloring F C) :
    Fractional F (Fintype.card C) := by
  classical
  obtain ⟨f,hf⟩ := h
  refine ⟨C,inferInstance,fun _ => 1,fun x c => c = f x,fun _ => inferInstance,
    fun _ => zero_le_one,?_,?_,?_⟩
  · intro c x y hx hy g
    exact hf x y g (hx.symm.trans hy)
  · intro x
    simp
  · simp

theorem Clique.le_fractional [Fintype C] (h : Clique F C)
    {t : ℝ} (g : Fractional F t) : (Fintype.card C : ℝ) ≤ t := by
  classical
  obtain ⟨f,hf⟩ := h
  obtain ⟨M,_,w,take,_,hw,indep,cov,rfl⟩ := g
  have piece : ∀ c : M, (∑ i, if take (f i) c then w c else 0) ≤ w c := by
    intro c
    by_cases a : ∃ i, take (f i) c
    · obtain ⟨i,hi⟩ := a
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ ne
        exact if_neg (fun h => indep c _ _ h hi (hf j i ne))
      · simp
    · have z : ∀ i, ¬ take (f i) c := fun i e => a ⟨i,e⟩
      simpa [z] using hw c
  calc
    (Fintype.card C : ℝ) = ∑ _i : C, (1 : ℝ) := by simp
    _ ≤ ∑ i : C, ∑ c : M, if take (f i) c then w c else 0 :=
      Finset.sum_le_sum (fun i _ => cov (f i))
    _ = ∑ c : M, ∑ i : C, if take (f i) c then w c else 0 := Finset.sum_comm
    _ ≤ ∑ c : M, w c := Finset.sum_le_sum (fun c _ => piece c)

theorem parameters [Finite X] (g : Functional F)
    (a : Clique F (Fin k)) (d : Coloring F (Fin k)) :
    cliqueNumber F = k ∧ fractionalChromatic F = (k : ℝ) ∧ chromatic F = k := by
  classical
  have lower : ∀ n, Coloring F (Fin n) → k ≤ n := by
    intro n hn
    simpa [Nat.card_eq_fintype_card] using clique_le_coloring a hn
  have upper : ∀ n, Clique F (Fin n) → n ≤ k := by
    intro n hn
    simpa [Nat.card_eq_fintype_card] using clique_le_coloring hn d
  have bound : k ≤ Nat.card X := by
    have he := a.size_le g
    rwa [Nat.card_eq_fintype_card,Fintype.card_fin] at he
  refine ⟨?_,?_,minCost.eq d lower⟩
  · unfold cliqueNumber
    exact le_antisymm (upper _ (Nat.findGreatest_spec (P := fun m => Clique F (Fin m)) bound a)) (Nat.le_findGreatest (P := fun m => Clique F (Fin m)) bound a)
  · have hc : Fractional F k := by simpa using d.fractional
    have hl : ∀ t : ℝ, Fractional F t → (k : ℝ) ≤ t :=
      fun _ h => by simpa using a.le_fractional h
    unfold fractionalChromatic
    exact le_antisymm (csInf_le (s := {t : ℝ | Fractional F t}) ⟨(k : ℝ),fun _ h => hl _ h⟩ hc)
      (le_csInf (s := {t : ℝ | Fractional F t}) ⟨_,hc⟩ (fun _ h => hl _ h))

theorem SameCost.parameters [Finite X] (h : SameCost F (indexTask k)) (g : Functional F) :
    cliqueNumber F = 2^k ∧ fractionalChromatic F = (2 : ℝ)^k ∧ chromatic F = 2^k := by
  have he : Fintype.card (Bits k) = 2^k := by simp [Bits,Fintype.card_fun]
  let e := Fintype.equivFinOfCardEq he
  obtain ⟨a,d⟩ := h.graph
  simpa using FirstBatch.II.parameters g (a.reindex e.symm) (d.reindex e)

theorem Expr.graph (a : Expr) {n : ℕ} (hn : 0 < n) :
    cliqueNumber (a.compile.task n) = 2^(a.compile.k n) ∧
    fractionalChromatic (a.compile.task n) = (2 : ℝ)^(a.compile.k n) ∧
    chromatic (a.compile.task n) = 2^(a.compile.k n) := by
  haveI := a.finite.1
  exact (a.compile.local_index hn).parameters (a.compile.sep.functional n)

end FirstBatch.II
