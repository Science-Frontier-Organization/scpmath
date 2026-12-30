import FirstBatch.IV.WindowTail
import FirstBatch.IV.PPPTriangle
import FirstBatch.IV.ContinuousModel

/-! # Omission and occupation in the same physical windows of the Poisson model -/

open MeasureTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Windows
noncomputable section
open Poisson

variable {Ω : Type*} {A : ℕ → Ω → Cloud}
  {b i j r N : ℕ} {T : Finset ℕ}

def wall (b r : ℕ) := clock b (edge r)
def tile (b r : ℕ) := wedge (wall b r) (wall b (r+1))
def extent (b r : ℕ) := ⌈wall b r⌉₊ + 1

lemma wall_lt_extent (b r : ℕ) : wall b r < extent b r := by
  rw [extent,Nat.cast_succ]
  linarith [Nat.le_ceil (wall b r)]

lemma wall_mono (b : ℕ) : Monotone (wall b) := (clock_mono b).comp edge_strict.monotone

lemma wall_gap (b r : ℕ) : wall b (r+1) - wall b r = height b := by
  rw [wall,wall,clock_edge,clock_edge,Nat.cast_succ]
  ring

lemma tile_area (b r : ℕ) : volume (tile b r) = ENNReal.ofReal ((height b)^2/2) := by
  rw [tile,wedge_area (wall_mono b (Nat.le_succ r)),wall_gap]

lemma tile_disjoint (b : ℕ) (ht : i < j) : Disjoint (tile b i) (tile b j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact not_lt_of_ge (hx.2.2.trans ((wall_mono b ht).trans hy.1)) hy.2.1

lemma tiles_area (b : ℕ) (T : Finset ℕ) :
    volume (⋃ r ∈ T, tile b r) = ENNReal.ofReal (T.card * ((height b)^2/2)) := by
  have hd : Set.PairwiseDisjoint (↑T) (tile b) := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact tile_disjoint b h
    · exact (tile_disjoint b h).symm
  rw [measure_biUnion_finset hd (fun _ _ => wedge_measurable ..)]
  simp only [tile_area,sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

def cloudHit (A : ℕ → Ω → Cloud) (b r : ℕ) : Set Ω :=
  {ω | ¬ avoids (A (extent b (r+1)) ω) (tile b r)}

lemma cloudHit_eq {ω : Ω} (h : coherent A ω) (hn : wall b (r+1) < N) :
    ω ∈ cloudHit A b r ↔ ∃ x ∈ A N ω, x ∈ tile b r := by
  have hw := window_consistent h hn (wall b r)
  change ¬ (∀ x ∈ A (extent b (r+1)) ω, x ∉ tile b r) ↔ _
  push_neg
  have he (m : ℕ) : (∃ x ∈ A m ω, x ∈ tile b r) ↔
      (windowPoints (wall b r) (wall b (r+1)) (A m ω)).Nonempty := by
    simp only [Finset.Nonempty,windowPoints,mem_filter,tile,wedge,Set.mem_setOf_eq]
  rw [he,he,extent,hw]

variable [MeasurableSpace Ω] {P : Measure Ω}

lemma cloudHit_measurable (p : Process P A volume) (b r : ℕ) :
    MeasurableSet (cloudHit A b r) :=
  (p.measurable _ _ (wedge_measurable _ _)
    (wedge_subset (clock_nonneg _ _) (wall_lt_extent b (r+1)))).compl

omit [MeasurableSpace Ω] in
lemma all_omitted {ω : Ω} (h : coherent A ω)
    (hu : ∀ r ∈ T, wall b (r+1) < N) :
    (∀ r ∈ T, ω ∉ cloudHit A b r) ↔ avoids (A N ω) (⋃ r ∈ T, tile b r) := by
  constructor
  · intro he x hx hh
    obtain ⟨r,hr,hy⟩ := Set.mem_iUnion₂.mp hh
    exact he r hr ((cloudHit_eq h (hu r hr)).mpr ⟨x,hx,hy⟩)
  · intro he r hr hh
    obtain ⟨x,hx,hy⟩ := (cloudHit_eq h (hu r hr)).mp hh
    exact he x hx (Set.mem_iUnion₂.mpr ⟨r,hr,hy⟩)

theorem cloud_rare (p : Process P A volume) (hb : 0 < b) :
    RareEmpty P (cloudHit A b) := by
  intro T _
  let m := T.sup fun r => r+1
  let N := extent b m
  have hu (r) (hr : r ∈ T) : wall b (r+1) < N :=
    (wall_mono b (le_sup (f := fun r => r+1) hr)).trans_lt (wall_lt_extent _ _)
  have he : {ω | ∀ r ∈ T, ω ∉ cloudHit A b r} =ᵐ[P]
      {ω | avoids (A N ω) (⋃ r ∈ T, tile b r)} := by
    filter_upwards [p.consistent] with ω hω
    exact propext (all_omitted hω hu)
  have hm : MeasurableSet (⋃ r ∈ T, tile b r) :=
    MeasurableSet.biUnion T.countable_toSet (fun _ _ => wedge_measurable _ _)
  have hs : (⋃ r ∈ T, tile b r) ⊆ triangle N :=
    Set.iUnion₂_subset fun r hr => wedge_subset (clock_nonneg _ _) (hu r hr)
  rw [measureReal_def,measure_congr he,p.void N _ hm hs,tiles_area,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    ← mul_neg,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [height_ge hb,Real.add_one_le_exp ((height b)^2/2)]

end
end FirstBatch.IV.Windows
