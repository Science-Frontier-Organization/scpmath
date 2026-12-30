import FirstBatch.II.InformationTapes

/-!
# A separate private tape for the receiver

Here S consists only of the public randomness. T and R are the independent
private tapes of Alice and Bob. In particular, Bob's private tape is omitted
from the information on which the optimal predictor conditions.
-/

namespace FirstBatch.II.Information
open Finset Real
open scoped Classical
noncomputable section

variable {k b : ℕ} {X : Type} [Fintype X]

open MeasureTheory
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : S → T → Bits k → Bits b} {D : S → Bits b → Bits k} {ε : ℝ}

variable {R : Type*} [MeasurableSpace R] {W : Measure R} [IsProbabilityMeasure W]
    {B : S → R → Bits b → Bits k}

def Readable (B : S → R → Bits b → Bits k) :=
  ∀ m j, Observable (fun w : S × R => B w.1 w.2 m j)

def response (W : Measure R) [IsProbabilityMeasure W] (B : S → R → Bits b → Bits k)
    (hb : Readable B) : S → Decoder k b :=
  fun s m j => Law.collapse W ((hb m j).comp (measurable_prodMk_left (x := s)))

/-- Fubini in both private tapes recovers the per-pair error probability
for the original randomized encoder and randomized decoder. -/
theorem three_tape_risk (P : Measure S) (Q : Measure T) (W : Measure R)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure W]
    (ha : Visible A) (hb : Readable B) (z : Bits k) (j : Fin k) :
    let f := fun s => risk (channel Q A ha s) (response W B hb s) z j
    Integrable f P ∧ (∫ s, f s ∂P) =
      ∫ w : (S × T) × R, err (B w.1.1 w.2 (A w.1.1 w.1.2 z) j) (z j)
        ∂(P.prod Q).prod W := by
  let g := fun w : (S × T) × R => err (B w.1.1 w.2 (A w.1.1 w.1.2 z) j) (z j)
  have hb' : Observable (fun w : S × R => B w.1 w.2) :=
    Observable.pi fun m => Observable.pi (hb m)
  have hm : Measurable (fun w : (S × T) × R => (w.1.1,w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hi : Integrable g ((P.prod Q).prod W) :=
    integrable_observable _ (((ha z).comp measurable_fst).pair (hb'.comp hm))
      (fun u => err (u.2 u.1 j) (z j))
  have hst := hi.integral_prod_left
  have eq := (integral_prod g hi).trans (integral_prod _ hst)
  simp only [risk,channel,response,Law.collapse_mean]
  exact ⟨hst.integral_prod_left,eq.symm⟩

theorem three_tape_information (ha : Visible A) (hb : Readable B)
    (he : ε < 1/2)
    (h : ∀ z j, (∫ w : (S × T) × R, err (B w.1.1 w.2 (A w.1.1 w.1.2 z) j) (z j)
      ∂(P.prod Q).prod W) ≤ ε) :
    Bounds P (channel Q A ha) ε := by
  apply (channel_regular Q ha).information_bound (d := response W B hb) _ he
  intro z j
  have hs := three_tape_risk P Q W ha hb z j
  exact ⟨hs.1,hs.2.trans_le (h z j)⟩

end
end FirstBatch.II.Information
