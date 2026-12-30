import FirstBatch.IV.PPPCutBoxes
import FirstBatch.IV.PPPTriangle

/-! # Geometry of the triangles and the truncated crossing box -/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory Finset Real
open scoped Classical ENNReal
noncomputable section

lemma tile_measurable (a : ℝ) : MeasurableSet (tile a) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

lemma tile_area (a : ℝ) : volume (tile a) = ENNReal.ofReal (1/2) := by
  have z : volume {p : Plane | p.2 = a+1} = 0 := by
    rw [show {p : Plane | p.2 = a+1} = Set.univ ×ˢ ({a+1} : Set ℝ) by ext; simp,
      Measure.volume_eq_prod,Measure.prod_prod]
    simp
  have h : ∀ᵐ p : Plane ∂volume, p.2 ≠ a+1 := by rw [ae_iff]; simpa using z
  have e : tile a =ᵐ[volume] wedge a (a+1) := by
    filter_upwards [h] with p hp
    change (a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < a+1) = (a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a+1)
    rw [show p.2 ≤ a+1 ↔ p.2 < a+1 from le_iff_lt_or_eq.trans (or_iff_left hp)]
  rw [measure_congr e,wedge_area (by linarith : a ≤ a+1)]
  norm_num

lemma tile_mean (a : ℝ) {ρ : Measure Plane} (hr : Intensity ρ) : 1/2 ≤ ρ.real (tile a) := by
  have h : ρ (tile a) ≠ ∞ := by
    refine ne_of_lt ((hr.2 (tile a)).trans_lt ?_)
    rw [two_smul,Measure.add_apply,tile_area]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  have e := ENNReal.toReal_mono h (hr.1 (tile a))
  rwa [tile_area,ENNReal.toReal_ofReal (by norm_num)] at e

lemma tile_disjoint {a b : ℝ} (h : a+1 ≤ b) : Disjoint (tile a) (tile b) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨_,x,y⟩ ⟨z,_,_⟩
  linarith

abbrev Side (k : Index) := Fin k.1 ⊕ Fin k.2
def start (u : ℝ) (k : Index) : Side k → ℝ :=
  Sum.elim (fun i => left u i) (fun j => right u j)

def region (s u t : ℝ) (k : Index) : Option (Side k) → Set Plane
  | none => box s u t k
  | some r => tile (start u k r)

variable {s u t : ℝ} {k : Index} {N : ℕ}

lemma start_separated (u : ℝ) (k : Index) {i j : Side k} (h : i ≠ j) :
    start u k i + 1 ≤ start u k j ∨ start u k j + 1 ≤ start u k i := by
  have ord {n : ℕ} {a b : Fin n} (ne : a ≠ b) :
      (a.val:ℝ)+1 ≤ b.val ∨ (b.val:ℝ)+1 ≤ a.val := by
    exact_mod_cast (show a.val+1 ≤ b.val ∨ b.val+1 ≤ a.val by omega)
  rcases i with i|i <;> rcases j with j|j <;> simp only [start,Sum.elim_inl,
    Sum.elim_inr,left,right]
  · rcases ord (show i ≠ j by rintro rfl; exact h rfl) with h|h
    · right; linarith
    · left; linarith
  · left; linarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
  · right; linarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
  · rcases ord (show i ≠ j by rintro rfl; exact h rfl) with h|h
    · left; linarith
    · right; linarith

lemma start_side (u : ℝ) (k : Index) (i : Side k) :
    start u k i + 1 ≤ u ∨ u ≤ start u k i := by
  rcases i with i|i
  · left
    change u-((i.val:ℝ)+1)+1 ≤ u
    linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  · right
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma start_bounds (hs : s ≤ u) (ht : u ≤ t) (hk : k ∈ bins s u t) (i : Side k) :
    s ≤ start u k i ∧ start u k i + 1 ≤ t := by
  obtain ⟨h₁,h₂⟩ := bins_iff.mp hk
  rcases i with i|i
  · have h : (i.val:ℝ)+1 ≤ u-s :=
      (show (i.val:ℝ)+1 ≤ (k.1:ℝ) by exact_mod_cast i.isLt).trans
        ((Nat.cast_le.mpr h₁).trans (Nat.floor_le (sub_nonneg.mpr hs)))
    change s ≤ u-((i.val:ℝ)+1) ∧ u-((i.val:ℝ)+1)+1 ≤ t
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  · have h : (i.val:ℝ)+1 ≤ t-u :=
      (show (i.val:ℝ)+1 ≤ (k.2:ℝ) by exact_mod_cast i.isLt).trans
        ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (sub_nonneg.mpr ht)))
    change s ≤ u+(i.val:ℝ) ∧ u+(i.val:ℝ)+1 ≤ t
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

lemma box_tile_disjoint (s u t : ℝ) (k : Index) (i : Side k) :
    Disjoint (box s u t k) (tile (start u k i)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨⟨_,a,b,_⟩,_⟩ ⟨x,_,y⟩
  rcases start_side u k i with h|h <;> linarith

lemma region_measurable (s u t : ℝ) (k : Index) (i : Option (Side k)) :
    MeasurableSet (region s u t k i) := by
  cases i
  · exact box_measurable ..
  · exact tile_measurable _

lemma region_subset (h₀ : 0 ≤ s) (hs : s ≤ u) (ht : u ≤ t) (hn : t < N)
    (hk : k ∈ bins s u t) (i : Option (Side k)) : region s u t k i ⊆ triangle N := by
  cases i with
  | none => exact box_subset h₀ hn u k
  | some i =>
    obtain ⟨a,b⟩ := start_bounds hs ht hk i
    rintro z ⟨c,d,e⟩
    exact ⟨h₀.trans (a.trans c),d,e.trans (b.trans_lt hn)⟩

lemma region_disjoint (s u t : ℝ) (k : Index) :
    Pairwise (fun i j => Disjoint (region s u t k i) (region s u t k j)) := by
  rintro (_|i) (_|j) h
  · exact (h rfl).elim
  · exact box_tile_disjoint ..
  · exact (box_tile_disjoint ..).symm
  · rcases start_separated u k (show i ≠ j by rintro rfl; exact h rfl) with e|e
    · exact tile_disjoint e
    · exact (tile_disjoint e).symm

lemma sum_active (u : ℝ) (C : Cloud) (k : Index) :
    (∑ i : Side k, active C (start u k i)) = Aij u C k.1 k.2 := by
  rw [Fintype.sum_sum_type,Aij,AL,AR,
    ←Fin.sum_univ_eq_sum_range (fun i => active C (left u i)),
    ←Fin.sum_univ_eq_sum_range (fun j => active C (right u j))]
  rfl

end
end FirstBatch.IV.Poisson.Cut
