import FirstBatch.IV.Witness
import FirstBatch.IV.WindowEvent

/-! # Every removed discrete slot has short interior witnesses in its prefix -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid Slot

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b n m i j r : ℕ} {R : ℝ} {hb : 0 < b}
    {z : Sample b × Ω} {x : Sample b} {D : Finset (ℕ × Fin b)}

def discLong (x : Sample b) (R : ℝ) (s : ℕ × Fin b) :=
  Long b R (x s).val (s.1+1)

def discFits (x : Sample b) (r : ℕ) (w : ℕ × Fin b) :=
  edge r ≤ (x w).val ∧ w.1+1 < edge (r+1)

lemma disc_fits (hr : 0 < r) (hx : x ∈ discHit hb r) :
    ∃ w, discFits x r w := by
  obtain ⟨u,hu,he⟩ := hx
  have hp := (edge_pos hr).trans_le (mem_Ico.mp hu).1
  exact ⟨first hb u,he,(first_row hb hp).trans_lt (mem_Ico.mp hu).2⟩

lemma fits_short (hR : 16*height b ≤ R) (hb : 0 < b) {w : ℕ × Fin b}
    (hw : discFits x r w) : ¬ discLong x R w := by
  intro h
  have h₁ : wall b r ≤ clock b (x w).val := clock_mono b hw.1
  have h₂ : clock b (w.1+1) ≤ wall b (r+1) := clock_mono b hw.2.le
  linarith [h.2,wall_gap b r,height_pos hb]

lemma disc_witnesses (hz : z ∈ good hb A n R) (hm : m ≤ n)
    (hd : D ⊆ slots b m) (hL : ∀ s ∈ D, discLong z.1 R s)
    (s : ℕ × Fin b) (hs : s ∈ D) :
    Witnesses (sep (pointerArc (history z.1))) (depth b R) (slots b m \ D) s := by
  letI : Nonempty (ℕ × Fin b) := ⟨s⟩
  let i := (z.1 s).val
  let H := occupied (discHit hb) z.1 (run b i R)
  have hm' : s.1+1 ≤ m := (mem_slots _ _ _).mp (hd hs)
  have hi : i ≤ n := (z.1 s).isLt.le.trans (hm'.trans hm)
  have hl : Long b R i (s.1+1) := hL s hs
  have he (r) (hr : r ∈ H) : i < edge r ∧ edge (r+1) < s.1+1 :=
    ⟨run_left hb (mem_filter.mp hr).1,run_right hb hz.1 hl (mem_filter.mp hr).1⟩
  refine select (Fits := discFits z.1) (sep_symm _) (fun w _ => sep_irrefl _ w)
    (hz.2.1 i hi) ?_ ?_ ?_ ?_
  · intro r hr
    exact disc_fits (run_positive hb (mem_filter.mp hr).1) (mem_filter.mp hr).2
  · intro r hr w hw
    exact mem_sdiff.mpr ⟨(mem_slots _ _ _).mpr
      (hw.2.le.trans ((he r hr).2.le.trans hm')),fun h => fits_short hz.1 hb hw (hL w h)⟩
  · intro r hr w hw q hq
    exact hq.imp (fun h => (hw.2.le.trans (he r hr).2.le).trans h)
      (fun h => h.trans ((he r hr).1.le.trans hw.1))
  · intro r _ t _ hrt u v hu hv
    exact Or.inl (hu.2.le.trans ((edge_strict.monotone hrt).trans hv.1))

theorem disc_delete (hz : z ∈ good hb A n R) (hm : m ≤ n)
    (hd : D ⊆ slots b m) (hL : ∀ s ∈ D, discLong z.1 R s) :
    loss (sep (pointerArc (history z.1))) (slots b m) D ≤
      D.card * (1/2:ℝ)^depth b R :=
  witnessed_loss (sep_symm _) (fun w _ => sep_irrefl _ w) hd
    (disc_witnesses hz hm hd hL)

end
end FirstBatch.IV.Windows
