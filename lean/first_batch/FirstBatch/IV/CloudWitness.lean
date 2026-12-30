import FirstBatch.IV.Witness
import FirstBatch.IV.WindowEvent
import FirstBatch.IV.Alignment

/-! # Every removed Poisson interval has short interior witnesses in its prefix -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b n m i j r : ℕ} {R : ℝ} {hb : 0 < b}
    {z : Sample b × Ω} {ω : Ω} {D : Cloud}

def cloudLong (b : ℕ) (R : ℝ) (x : Plane) :=
  ∃ i j, inCell b i x.1 ∧ inCell b j x.2 ∧ Long b R i j

def cloudPrefix (A : ℕ → Ω → Cloud) (b m : ℕ) (ω : Ω) :=
  windowPoints 0 (clock b (m+1)) (A (horizon b m) ω)

lemma cloudPrefix_eq (A : ℕ → Ω → Cloud) (b m : ℕ) (ω : Ω) :
    logPacks pairwiseFit (cloudPrefix A b m ω) = F A ω (clock b (m+1)) := rfl

lemma fit_symm : Symmetric pairwiseFit := fun _ _ h => Or.symm h

lemma fit_irrefl (A : ℕ → Ω → Cloud) (b m : ℕ) (ω : Ω) (x) (hx : x ∈ cloudPrefix A b m ω) :
    ¬ pairwiseFit x x :=
  have h := not_le_of_gt (mem_filter.mp hx).2.2.1
  not_or.mpr ⟨h,h⟩

lemma cloudPrefix_mono (h : coherent A ω) (b : ℕ) (hm : m ≤ n) :
    cloudPrefix A b m ω ⊆ cloudPrefix A b n ω := by
  have ht : clock b (m+1) ≤ clock b (n+1) := clock_mono b (Nat.succ_le_succ hm)
  have hn : clock b (n+1) < horizon b n := by linarith [horizon_ge b n]
  unfold cloudPrefix
  change windowPoints 0 (clock b (m+1)) (A (⌈clock b (m+1)⌉₊+1) ω) ⊆ _
  rw [window_consistent h (ht.trans_lt hn)]
  intro x hx
  obtain ⟨ha,hx,h₁,h₂⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ha,hx,h₁,h₂.trans ht⟩

lemma tile_short (hb : 0 < b) (hR : 16*height b ≤ R)
    {x : Plane} (hx : x ∈ tile b r) : ¬ cloudLong b R x := by
  rintro ⟨i,j,hi,hj,hl⟩
  have hv : edge r ≤ i := by
    have h : clock b (edge r) < clock b (i+1) := hx.1.trans_lt hi.2
    exact Nat.le_of_lt_succ ((clock_strict hb).lt_iff_lt.mp h)
  have h₁ : wall b r ≤ clock b i := clock_mono b hv
  have h₂ : clock b j ≤ wall b (r+1) := hj.1.trans hx.2.2
  linarith [hl.2,wall_gap b r,height_pos hb]

lemma cloud_witnesses (hz : z ∈ good hb A n R) (hc : coherent A z.2) (hm : m ≤ n)
    (hd : D ⊆ cloudPrefix A b m z.2) (hL : ∀ x ∈ D, cloudLong b R x)
    (x : Plane) (hx : x ∈ D) :
    Witnesses pairwiseFit (depth b R) (cloudPrefix A b m z.2 \ D) x := by
  obtain ⟨i,j,hi,hj,hl⟩ := hL x hx
  let H := occupied (cloudHit A b) z.2 (run b i R)
  have hy : x.2 ≤ clock b (m+1) := (mem_filter.mp (hd hx)).2.2.2
  have hj' := (clock_strict hb).le_iff_le.mp (hj.1.trans hy)
  have hi' : i ≤ n := by have := hl.1; omega
  have he (r) (hr : r ∈ H) : x.1 < wall b r ∧ wall b (r+1) < x.2 :=
    ⟨hi.2.trans_le (clock_mono b (run_left hb (mem_filter.mp hr).1)),
      ((clock_strict hb) (run_right hb hz.1 hl (mem_filter.mp hr).1)).trans_le hj.1⟩
  refine select (Fits := fun r t => t ∈ A (horizon b m) z.2 ∧ t ∈ tile b r)
    fit_symm (fun _ ht => fit_irrefl _ _ _ _ _ (mem_sdiff.mp ht).1)
    (hz.2.2 i hi') ?_ ?_ ?_ ?_
  · intro r hr
    have hu : wall b (r+1) < horizon b m :=
      (he r hr).2.trans_le (hy.trans (by linarith [horizon_ge b m]))
    exact (cloudHit_eq hc hu).mp (mem_filter.mp hr).2
  · rintro r hr t ⟨ht,hy'⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,(clock_nonneg _ _).trans hy'.1,hy'.2.1,
        hy'.2.2.trans ((he r hr).2.le.trans hy)⟩,
      fun h => tile_short hb hz.1 hy' (hL t h)⟩
  · rintro r hr t ⟨_,ht⟩ q hq
    exact hq.imp (fun h => ht.2.2.trans ((he r hr).2.le.trans h))
      (fun h => h.trans ((he r hr).1.le.trans ht.1))
  · rintro r _ s _ hrs t u ⟨_,ht⟩ ⟨_,hu⟩
    exact Or.inl (ht.2.2.trans ((wall_mono b hrs).trans hu.1))

theorem cloud_delete (hz : z ∈ good hb A n R) (hc : coherent A z.2) (hm : m ≤ n)
    (hd : D ⊆ cloudPrefix A b m z.2) (hL : ∀ x ∈ D, cloudLong b R x) :
    loss pairwiseFit (cloudPrefix A b m z.2) D ≤ D.card * (1/2:ℝ)^depth b R :=
  witnessed_loss fit_symm (fit_irrefl _ _ _ _) hd (cloud_witnesses hz hc hm hd hL)

end
end FirstBatch.IV.Windows
