import FirstBatch.IV.BoxCuts
import FirstBatch.IV.BoxClean

/-! # All four stages of the constructive comparison, equation (5.33) -/

open Finset MeasureTheory
open scoped Classical

namespace FirstBatch.IV.Boxes
noncomputable section
open Poisson Windows ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω} {b n m : ℕ} {R : ℝ}

private lemma loss_triangle {a b c d e l u w : ℝ} (h₁ : 0 ≤ a-b)
    (h₂ : 0 ≤ c-d) (h₃ : 0 ≤ d-e) (hl : a-b + (c-d) ≤ l)
    (hu : d-e ≤ u) (hw : |b-e| ≤ w) : |a-c| ≤ l+u+w := by
  rw [abs_le] at hw ⊢
  constructor <;> linarith

theorem equation533 (hb : 0 < b) (x : Sample b) (hc : coherent A ω) (hm : m ≤ n)
    (hclear : clearAt (A (horizon b n) ω) (clock b (m+1))) (R : ℝ) :
    |L (history x) m - F A ω (clock b (m+1))| ≤
      charge hb A n R (x,ω) + diagCost A b n ω +
      (Marked.mismatch x (A (horizon b n) ω) n R + 4*Collision.J b n R (A (horizon b n) ω)) := by
  let S := cloudPrefix A b m ω
  let D := dRemove x m R
  let E := cRemove S b R
  let H := diagonals (S \ E) b
  let Q := sep (pointerArc (history x))
  have he : L (history x) m = logPacks Q (slots b m) := by
    rw [L,← interval_representation]
    rfl
  rw [he,← cloudPrefix_eq]
  have hl := all_deletions (z := (x,ω)) (D := D) (E := E) (R := R) hb hc hm
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hd := diagonal_loss (S := S \ E) (D := H) hc hb hm sdiff_subset (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)
  refine loss_triangle (loss_nonneg Q (slots b m) D) (loss_nonneg pairwiseFit S E)
    (loss_nonneg pairwiseFit (S \ E) H) hl hd ?_
  have hs : (S \ E) \ H =
      past (Prod.fst ∘ cKey b) m (cShort (A (horizon b n) ω) b n R) :=
    c_cut hb hc hm hclear R
  rw [hs,show slots b m \ D = _ from d_cut x hm R]
  exact short_compare hb x (A (horizon b n) ω) n R m

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- A single event of full probability suffices for all prefixes and
every choice of cutoff. No distributional hypothesis on X is used here. -/
theorem simultaneous (h : Process P A volume) (hb : 0 < b) (n : ℕ)
    (X : Ω → Sample b) :
    ∀ᵐ ω ∂P, ∀ R, discrepancy b n A (X ω,ω) ≤
      charge hb A n R (X ω,ω) + diagCost A b n ω +
      (Marked.mismatch (X ω) (A (horizon b n) ω) n R +
        4*Collision.J b n R (A (horizon b n) ω)) := by
  have he : ∀ᵐ ω ∂P, ∀ m : ℕ, clearAt (A (horizon b n) ω) (clock b (m+1)) := by
    apply ae_all_iff.mpr
    intro m
    filter_upwards [h.clear (clock b (m+1))] with ω hω
    exact hω _
  filter_upwards [h.consistent,he] with ω hc hω R
  exact prefixMax_le fun m hm => equation533 hb (X ω) hc hm (hω m) R

end
end FirstBatch.IV.Boxes
