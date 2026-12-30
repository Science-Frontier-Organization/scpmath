import FirstBatch.IV.ContinuousModel
import FirstBatch.IV.Projection

/-! # A sufficiently fine raster preserves every labelled comparison -/

open MeasureTheory Finset Filter
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

def atCell (M : ℕ) (x : ℝ) := ⌊(M:ℝ)*x⌋₊

lemma cell_mono (M : ℕ) : Monotone (atCell M) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M))

lemma cell_nat (M n : ℕ) : atCell M n = n*M := by
  rw [atCell,mul_comm,← Nat.cast_mul,Nat.floor_natCast]

lemma eventually_cell_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∀ᶠ M : ℕ in atTop, atCell M x < atCell M y := by
  have ht : Tendsto (fun M : ℕ => (M:ℝ)*(y-x)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with M hM
  apply Nat.lt_of_not_ge
  intro hn
  have h' := (Nat.lt_floor_add_one ((M:ℝ)*y)).trans_le (add_le_add
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hx))) le_rfl)
  nlinarith

lemma eventually_cell_ne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≠ y) :
    ∀ᶠ M : ℕ in atTop, atCell M x ≠ atCell M y := by
  rcases lt_or_gt_of_ne h with h|h
  · exact (eventually_cell_lt hx h).mono fun _ e => e.ne
  · exact (eventually_cell_lt hy h).mono fun _ e => e.ne'

lemma eventually_cell_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≠ y) :
    ∀ᶠ M : ℕ in atTop, (atCell M x < atCell M y ↔ x ≤ y) := by
  filter_upwards [eventually_cell_ne hx hy h] with M hM
  exact ⟨fun e => (lt_of_not_ge (fun a => not_le.mpr e (cell_mono _ a))).le,
    fun e => (cell_mono _ e).lt_of_ne hM⟩

variable {S : Cloud} {N M : ℕ} {s t : ℝ}

def accurate (M N : ℕ) (S : Cloud) :=
  (∀ p ∈ S, pixel M p ∈ Grid.window 0 (N*M)) ∧ Set.InjOn (pixel M) S ∧
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (pairwiseFit p q ↔ sep arc (pixel M p) (pixel M q))

lemma eventually_valid (hv : ∀ p ∈ S, p ∈ triangle N) :
    ∀ᶠ M : ℕ in atTop, ∀ p ∈ S, pixel M p ∈ Grid.window 0 (N*M) := by
  rw [eventually_all_finset]
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := hv p hp
  filter_upwards [eventually_cell_lt h₁ h₂,eventually_cell_lt (h₁.trans h₂.le) h₃]
    with M ha hb
  rw [cell_nat] at hb
  exact mem_window.mpr ⟨Nat.zero_le _,ha,hb⟩

lemma eventually_inj (hv : ∀ p ∈ S, p ∈ triangle N) (hd : separated S) :
    ∀ᶠ M : ℕ in atTop, Set.InjOn (pixel M) S := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      atCell M p.1 ≠ atCell M q.1 := by
    rw [eventually_all_finset]
    intro p hp
    rw [eventually_all_finset]
    intro q hq
    by_cases he : p = q
    · simp [he]
    · exact (eventually_cell_ne (hv p hp).1 (hv q hq).1 (hd p hp q hq he).1).mono
        fun _ hn _ => hn
  filter_upwards [h] with M hM p hp q hq he
  exact by_contradiction fun hne => hM p hp q hq hne (congrArg Prod.fst he)

theorem eventually_accurate (hv : ∀ p ∈ S, p ∈ triangle N) (hd : separated S) :
    ∀ᶠ M : ℕ in atTop, accurate M N S := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      (atCell M p.2 < atCell M q.1 ↔ p.2 ≤ q.1) := by
    rw [eventually_all_finset]
    intro p hp
    rw [eventually_all_finset]
    intro q hq
    by_cases he : p = q
    · simp [he]
    · exact (eventually_cell_iff ((hv p hp).1.trans (hv p hp).2.1.le) (hv q hq).1
        (hd p hp q hq he).2.2.1).mono fun _ hn _ => hn
  filter_upwards [h,eventually_valid hv,eventually_inj hv hd] with M hM ha hb
  refine ⟨ha,hb,fun p hp q hq hne => ?_⟩
  rw [sep_iff (mem_window.mp (ha p hp)).2.1 (mem_window.mp (ha q hq)).2.1]
  exact or_congr (hM p hp q hq hne).symm (hM q hq p hp hne.symm).symm

lemma raster_full (hv : ∀ p ∈ S, p ∈ triangle N) (ha : accurate M N S) :
    raster M N S = S.image (pixel M) := by
  rw [raster,filter_eq_self.mpr hv]
  apply inter_eq_left.mpr
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  exact ha.1 p hp

lemma raster_subwindow (hv : ∀ p ∈ S, p ∈ triangle N) (ha : accurate M N S)
    {i j : ℕ} (h : ∀ p ∈ S,
      (i ≤ atCell M p.1 ↔ s ≤ p.1) ∧ (atCell M p.2 < j ↔ p.2 ≤ t)) :
    Grid.F (raster M N S ∩ Grid.window i j) = logPacks pairwiseFit (windowPoints s t S) := by
  have hw : raster M N S ∩ Grid.window i j = (windowPoints s t S).image (pixel M) := by
    rw [raster_full hv ha]
    ext e
    constructor
    · intro he
      obtain ⟨he,hg⟩ := mem_inter.mp he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      obtain ⟨hl,_,hr⟩ := mem_window.mp hg
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(h p hp).1.mp hl,(hv p hp).2.1,
        (h p hp).2.mp hr⟩,rfl⟩
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      obtain ⟨hp,hl,_,hr⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_image_of_mem _ hp,mem_window.mpr ⟨(h p hp).1.mpr hl,
        (mem_window.mp (ha.1 p hp)).2.1,(h p hp).2.mpr hr⟩⟩
  have hs : windowPoints s t S ⊆ S := filter_subset _ _
  rw [hw,Grid.F,logPacks,logPacks,countPacks_image (ha.2.1.mono hs)
    (fun p hp q hq he => ha.2.2 p (hs hp) q (hs hq) he)]

end
end FirstBatch.IV.Poisson
