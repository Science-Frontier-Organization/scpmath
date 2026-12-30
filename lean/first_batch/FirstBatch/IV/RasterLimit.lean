import FirstBatch.IV.RasterExact

/-! # Almost sure stabilization of the raster on fixed windows -/

open MeasureTheory Finset Filter
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω} {s t : ℝ} {N : ℕ}

lemma window_clear (h : coherent A ω) (ht : t ≤ N) (s : ℝ)
    (hc : ∀ n, clearAt (A n ω) t) :
    logZ A ω s t = logPacks pairwiseFit (windowPoints s t (A N ω)) := by
  have hn : t < ((N + 1 : ℕ):ℝ) := by rw [Nat.cast_succ]; linarith
  rw [logZ_window h hn,h N (N+1) (Nat.le_succ _)]
  congr 1
  ext p
  simp only [windowPoints,mem_filter]
  exact ⟨fun a => ⟨⟨a.1,(a.2.2.2.lt_of_ne (hc _ p a.1).2).trans_le ht⟩,a.2⟩,
    fun a => ⟨a.1.1,a.2⟩⟩

lemma raster_stable (h : coherent A ω) (hv : ∀ p ∈ A N ω, p ∈ triangle N)
    (hd : separated (A N ω)) (hc : ∀ n, clearAt (A n ω) t)
    (ht : t ≤ N) (s : ℝ) :
    ∀ᶠ M : ℕ in atTop,
      Grid.F (raster M N (A N ω) ∩ Grid.window (atCell M s) (atCell M t)) = logZ A ω s t := by
  have H : ∀ᶠ M : ℕ in atTop, ∀ p ∈ A N ω,
      (atCell M s ≤ atCell M p.1 ↔ s ≤ p.1) ∧ (atCell M p.2 < atCell M t ↔ p.2 ≤ t) := by
    rw [eventually_all_finset]
    intro p hp
    obtain ⟨hx,hxy,_⟩ := hv p hp
    have h₁ : ∀ᶠ M : ℕ in atTop, (atCell M s ≤ atCell M p.1 ↔ s ≤ p.1) := by
      rcases le_or_gt s p.1 with h|h
      · exact Eventually.of_forall fun _ => iff_of_true (cell_mono _ h) h
      · exact (eventually_cell_lt hx h).mono fun _ he =>
          iff_of_false (not_le.mpr he) (not_le.mpr h)
    have h₂ : ∀ᶠ M : ℕ in atTop, (atCell M p.2 < atCell M t ↔ p.2 ≤ t) := by
      rcases lt_or_gt_of_ne (hc N p hp).2 with h|h
      · exact (eventually_cell_lt (hx.trans hxy.le) h).mono fun _ he => iff_of_true he h.le
      · exact Eventually.of_forall fun _ =>
          iff_of_false (not_lt.mpr (cell_mono _ h.le)) (not_le.mpr h)
    exact h₁.and h₂
  filter_upwards [eventually_accurate hv hd,H] with M ha hM
  exact (raster_subwindow hv ha hM).trans (window_clear h ht s hc).symm

variable [MeasurableSpace Ω] {P : Measure Ω} {ρ : Measure Plane}

theorem Process.raster_window (h : Process P A ρ) (ht : t ≤ N) (s : ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
      Grid.F (raster M N (A N ω) ∩ Grid.window (atCell M s) (atCell M t)) = logZ A ω s t := by
  filter_upwards [h.consistent,h.valid,h.distinct,h.clear t] with ω hw hv hd hc
  exact raster_stable hw (hv N) (hd N) hc ht s

theorem Process.raster_integers (h : Process P A ρ) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, ∀ k ≤ N,
      Grid.F (raster M N (A N ω) ∩ Grid.window 0 (k*M)) = F A ω k := by
  have H : ∀ᵐ ω ∂P, ∀ k : ℕ, k ≤ N → ∀ᶠ M : ℕ in atTop,
      Grid.F (raster M N (A N ω) ∩ Grid.window 0 (k*M)) = F A ω k := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : k ≤ N
    · filter_upwards [h.raster_window (Nat.cast_le.mpr hk) 0] with ω hw _
      simpa [cell_nat,show ∀ M, atCell M 0 = 0 by simp [atCell],F] using hw
    · simp [hk]
  filter_upwards [H] with ω hw
  have hs : ∀ᶠ M : ℕ in atTop, ∀ k ∈ range (N+1),
      Grid.F (raster M N (A N ω) ∩ Grid.window 0 (k*M)) = F A ω k := by
    rw [eventually_all_finset]
    exact fun k hk => hw k (Nat.le_of_lt_succ (mem_range.mp hk))
  exact hs.mono fun _ he k hk => he k (mem_range.mpr (Nat.lt_succ_of_le hk))

end
end FirstBatch.IV.Poisson
