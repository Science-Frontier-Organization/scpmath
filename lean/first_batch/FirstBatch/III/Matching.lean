import FirstBatch.III.Cost
import FirstBatch.III.Rounding

/-! # The exact matching criterion for complete paths (equation 5) -/

noncomputable section
open Finset
namespace FirstBatch.III

variable {d : ℕ}

def pureNeighbors (T : Finset (Word d)) : Finset (Word d) :=
  univ.filter fun x => ∃ y ∈ T, r x y = 0

theorem mem_pureNeighbors {T : Finset (Word d)} {x : Word d} :
    x ∈ pureNeighbors T ↔ ∃ y ∈ T, r x y = 0 := by
  simp [pureNeighbors]

def mass {X : Type} [Fintype X] [DecidableEq X] (p : Law X) (T : Finset X) : ℝ :=
  p.mean fun x => if x ∈ T then 1 else 0

theorem mass_sum {X : Type} [Fintype X] [DecidableEq X] (p : Law X) (T : Finset X) :
    mass p T = ∑ x ∈ T, p x := by
  simp [mass, Law.mean, ← sum_filter]

theorem deficiency_le (p q : Law (Word d)) (T : Finset (Word d)) :
    mass q T - mass p (pureNeighbors T) ≤ η p q := by
  let f := fun x => 0 - (if x ∈ pureNeighbors T then 1 else 0 : ℝ)
  let g := fun y => if y ∈ T then (1 : ℝ) else 0
  have hf : Feasible Cost.exception.fare f g := by
    intro x y
    by_cases hr : r x y = 0 ∧ y ∈ T
    · have hx := mem_pureNeighbors.mpr ⟨y, hr.2, hr.1⟩
      simp [Cost.fare, f, g, hr.1, hr.2, hx]
    · simp only [Cost.fare, Cost.exception_apply, f, g]
      split_ifs <;> norm_num
      all_goals tauto
  have h := weak_dual hf p q
  unfold f g at h
  rw [Law.mean_sub, Law.mean_const] at h
  unfold mass η F
  linarith

private theorem deficiency_upper (p q : Law (Word d)) (B : ℝ)
    (hB : ∀ T, mass q T - mass p (pureNeighbors T) ≤ B) : η p q ≤ B := by
  obtain ⟨f, g, ht, he⟩ := strong_dual Cost.exception.fare_nonneg p q
  obtain ⟨y₀, _, hmin⟩ := exists_min_image univ g univ_nonempty
  obtain ⟨x₀, hx₀⟩ := ht.2 y₀
  let A := fun y => g y - g y₀
  let C := fun x => (0 - f x) - g y₀
  have ha (y) : 0 ≤ A y ∧ A y ≤ 1 := by
    refine ⟨sub_nonneg.mpr (hmin y (mem_univ _)), ?_⟩
    have h1 : Cost.exception.fare (x₀,y) ≤ 1 := by
      simp only [Cost.fare, Cost.exception_apply]
      split <;> norm_num
    unfold A
    linarith only [ht.1 x₀ y, h1, hx₀, Cost.exception.fare_nonneg (x₀,y₀)]
  have hc (x y) (hr : r x y = 0) : A y ≤ C x := by
    have hv := ht.1 x y
    rw [Cost.fare, hr, Cost.at_zero] at hv
    unfold A C
    linarith
  have he' : q.mean A - p.mean C = η p q := by
    unfold A C η F
    rw [Law.mean_sub, Law.mean_sub, Law.mean_sub, Law.mean_const, Law.mean_const,
      Law.mean_const, ← he]
    ring
  rw [← he']
  apply average_difference A q C p B
  intro t ht₀ _
  have hr₀ : rounded t 0 = 0 := rounded_zero ht₀
  have hr₁ : rounded t 1 = 1 := by simpa [hr₀] using rounded_one t 0
  let T := univ.filter fun y => rounded t (A y) = 1
  have hA (y) : (rounded t (A y) : ℝ) = if y ∈ T then 1 else 0 := by
    have hlo := rounded_mono t (ha y).1
    have hhi := rounded_mono t (ha y).2
    simp only [T, mem_filter, mem_univ, true_and]
    split
    next e => simp [e]
    next e => simp [show rounded t (A y) = 0 by omega]
  have hC (x) : (if x ∈ pureNeighbors T then 1 else 0 : ℝ) ≤ rounded t (C x) := by
    split
    next hx =>
      obtain ⟨y, hy, hxy⟩ := mem_pureNeighbors.mp hx
      have hy' := (mem_filter.mp hy).2
      have h := rounded_mono t (hc x y hxy)
      rw [hy'] at h
      exact_mod_cast h
    next =>
      have hv := rounded_mono t ((ha x).1.trans (hc x x (r_self x)))
      rw [hr₀] at hv
      exact_mod_cast hv
  simp_rw [hA]
  exact le_trans (sub_le_sub le_rfl (p.mean_mono hC)) (hB T)

/-- The largest Hall deficiency equals the smallest possible exceptional mass. -/
theorem matching (p q : Law (Word d)) :
    IsGreatest (Set.range (fun T => mass q T - mass p (pureNeighbors T))) (η p q) := by
  obtain ⟨T, _, hT⟩ := exists_max_image univ
    (fun T => mass q T - mass p (pureNeighbors T)) univ_nonempty
  refine ⟨⟨T, le_antisymm (deficiency_le p q T)
    (deficiency_upper p q _ fun U => hT U (mem_univ _))⟩, ?_⟩
  rintro _ ⟨U, rfl⟩
  exact deficiency_le p q U

end FirstBatch.III
