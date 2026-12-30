import FirstBatch.III.Flow

/-! # Cuts in the matching network -/

noncomputable section
open Finset
namespace FirstBatch.III.Network

variable {d : ℕ} {p q : Law (Word d)}

abbrev Vertices (d : ℕ) := Finset (Word d)
abbrev Cut (d : ℕ) := Vertices d × Vertices d

/-- The source side consists of the source itself, treatment paths in T,
and control paths in C. These are precisely the middle arcs crossing it. -/
def crossing (T C : Vertices d) : Finset (Word d × Word d) :=
  (T ×ˢ Cᶜ).filter fun a => r a.2 a.1 = 0

def capacity (p q : Law (Word d)) (s : Cut d) :=
  (∑ y ∈ s.1ᶜ, q y) + (∑ _ ∈ crossing s.1 s.2, (2:ℝ)) + ∑ x ∈ s.2, p x

lemma mass_compl (q : Law (Word d)) (T : Vertices d) :
    ∑ y ∈ Tᶜ, q y = 1 - mass q T := by
  rw [mass_sum,eq_sub_iff_add_eq,add_comm,sum_add_sum_compl,Law.total]

lemma mass_le_one (q : Law (Word d)) (T : Vertices d) : mass q T ≤ 1 := by
  rw [←sub_nonneg,←mass_compl]
  exact sum_nonneg fun y _ => q.nonneg y

lemma mass_mono (q : Law (Word d)) {T C : Vertices d} (h : T ⊆ C) : mass q T ≤ mass q C := by
  rw [mass_sum,mass_sum]
  exact sum_le_sum_of_subset_of_nonneg h fun y _ _ => q.nonneg y

lemma crossing_empty (T C : Vertices d) :
    crossing T C = ∅ ↔ pureNeighbors T ⊆ C := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,e⟩ := mem_pureNeighbors.mp hx
    by_contra hn
    have g : (y,x) ∈ crossing T C :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_compl.mpr hn⟩,e⟩
    simp [h] at g
  · intro h
    apply eq_empty_of_forall_not_mem
    rintro ⟨y,x⟩ e
    obtain ⟨hyx,rxy⟩ := mem_filter.mp e
    obtain ⟨hy,hx⟩ := mem_product.mp hyx
    exact mem_compl.mp hx (h (mem_pureNeighbors.mpr ⟨y,hy,rxy⟩))

theorem no_middle (p q : Law (Word d)) {T C : Vertices d} (h : pureNeighbors T ⊆ C) :
    capacity p q (T,C) = 1 - mass q T + mass p C := by
  simp only [capacity,(crossing_empty T C).mpr h,sum_empty,add_zero,mass_compl]
  rw [mass_sum p]

theorem neighbor_cut (p q : Law (Word d)) (T : Vertices d) :
    capacity p q (T,pureNeighbors T) = 1 - mass q T + mass p (pureNeighbors T) :=
  no_middle p q (Subset.refl _)

theorem source_cut (p q : Law (Word d)) : capacity p q (∅,∅) = 1 := by
  simp [capacity,crossing]

theorem crosses_middle (p q : Law (Word d)) {T C : Vertices d}
    (h : ¬ pureNeighbors T ⊆ C) : 2 ≤ capacity p q (T,C) := by
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr (mt (crossing_empty _ _).mp h)
  have e : (2:ℝ) ≤ ∑ _ ∈ crossing T C, (2:ℝ) :=
    single_le_sum (f := fun _ => (2:ℝ)) (fun _ _ => zero_le_two) hz
  exact e.trans ((le_add_of_nonneg_left (sum_nonneg fun y _ => q.nonneg y)).trans
    (le_add_of_nonneg_right (sum_nonneg fun x _ => p.nonneg x)))

theorem minimum_avoids_middle {s : Cut d}
    (h : ∀ u, capacity p q s ≤ capacity p q u) : crossing s.1 s.2 = ∅ := by
  rw [crossing_empty]
  by_contra e
  have g := (crosses_middle p q e).trans ((h (∅,∅)).trans_eq (source_cut p q))
  norm_num at g

/-- For fixed treatment side T, keeping just N(T) attains the cheapest cut. -/
theorem fixed_side (p q : Law (Word d)) (T C : Vertices d) :
    capacity p q (T,pureNeighbors T) ≤ capacity p q (T,C) := by
  by_cases h : pureNeighbors T ⊆ C
  · rw [neighbor_cut,no_middle p q h]
    exact add_le_add le_rfl (mass_mono p h)
  · refine le_trans ?_ (crosses_middle p q h)
    rw [neighbor_cut]
    have e : 0 ≤ mass q T := by
      rw [mass_sum]
      exact sum_nonneg fun y _ => q.nonneg y
    linarith [mass_le_one p (pureNeighbors T)]

namespace Flow

variable (f : Flow p q)

/-- Split the flow by treatment vertices on opposite sides of a cut. -/
theorem split_value (T : Vertices d) :
    f.value = (∑ y ∈ Tᶜ, f.col y) + ∑ x ∈ pureNeighbors T, ∑ y ∈ T, f.edge x y := by
  rw [←f.sum_col,←sum_add_sum_compl T,add_comm]
  congr 1
  unfold col
  rw [sum_comm]
  refine (sum_subset (subset_univ (pureNeighbors T)) ?_).symm
  intro x _ hx
  exact sum_eq_zero fun y hy => f.pure x y fun h =>
    hx (mem_pureNeighbors.mpr ⟨y,hy,h⟩)

theorem weak (s : Cut d) : f.value ≤ capacity p q s := by
  rcases s with ⟨T,C⟩
  refine le_trans ?_ (fixed_side p q T C)
  rw [split_value f T,neighbor_cut,←mass_compl,mass_sum]
  refine add_le_add (sum_le_sum fun y _ => f.source y) (sum_le_sum fun x _ => ?_)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun y _ _ => f.nonneg x y)).trans
    (f.sink x)

end Flow
end FirstBatch.III.Network
