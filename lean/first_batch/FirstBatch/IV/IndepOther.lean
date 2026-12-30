import FirstBatch.IV.Independent

/-! # Factoring tests of coordinates ignored by an observable -/

open Finset
open scoped Classical

namespace FirstBatch.IV.FiniteLaw.Independent
noncomputable section

variable {Ω ι κ : Type*} {J : Finset ι} {i : ι} {D : ι → FiniteLaw Ω}
  {R : FiniteLaw (ι → Ω)} (h : Independent D J R)
include h

lemma factor_other (z : Ω) (hi : i ∈ J) (f : Ω → ℝ) (g : (ι → Ω) → ℝ)
    (hg : ∀ x y, (∀ j ∈ J, j ≠ i → x j = y j) → g x = g y) :
    R.avg (fun x => f (x i) * g x) = (D i).avg f * R.avg g := by
  let K := J.erase i
  let t (w : K → Ω) (j : ι) := if hj : j ∈ K then w ⟨j,hj⟩ else z
  have he (x : ι → Ω) : g (t (K.restrict x)) = g x := by
    apply hg
    intro j hj hn
    have h' : j ∈ K := mem_erase.mpr ⟨hn,hj⟩
    simp [t,h']
  have h' := h.factor_restrict (K := K) hi (erase_subset _ _) (not_mem_erase _ _) f (fun x => g (t x))
  simpa only [he] using h'

lemma factor_multiple (z : Ω) (I : Finset κ) (e : κ → ι)
    (he : Set.InjOn e I) (hj : ∀ k ∈ I, e k ∈ J)
    (f : κ → Ω → ℝ) (g : (ι → Ω) → ℝ)
    (hg : ∀ k ∈ I, ∀ x y, (∀ j ∈ J, j ≠ e k → x j = y j) → g x = g y) :
    R.avg (fun x => (∏ k ∈ I, f k (x (e k))) * g x) =
      (∏ k ∈ I, (D (e k)).avg (f k)) * R.avg g := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hs : ∀ k ∈ I, k ∈ insert i I := fun _ hk => mem_insert_of_mem hk
    have he' : Set.InjOn e I := he.mono (coe_subset.mpr (subset_insert _ _))
    have hh := ih he' (fun k hk => hj k (hs _ hk)) (fun k hk => hg k (hs _ hk))
    simp only [prod_insert hi,mul_assoc]
    rw [← hh]
    apply h.factor_other z (hj i (mem_insert_self _ _)) (f i)
    intro x y hxy
    rw [hg i (mem_insert_self _ _) x y hxy]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    have hn : e k ≠ e i := fun heq => hi ((he (hs _ hk) (mem_insert_self _ _) heq) ▸ hk)
    rw [hxy _ (hj k (hs _ hk)) hn]

end
end FirstBatch.IV.FiniteLaw.Independent
