import FirstBatch.III.Encoding
import FirstBatch.III.Slice
import FirstBatch.III.Attainment

/-! # The sharp loss with all deletion tables

The maximum ranges over the control law as well as the two treatment laws.
The control is the same in the two compared costs. -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d a n : ℕ} {R : Type}

def gaps (report : Law (Word d) → R) (c : Cost) (τ : Prob) : Set ℝ :=
  {s | ∃ p q q' : Law (Word d), report q = report q' ∧ tv q q' = τ.val ∧
    |F c p q' - F c p q| = s}

def reported (E : Encoding d) (q : Law (Word d)) := table (q.map E.toEquiv)

theorem reported_original (d : ℕ) : reported (original d) = table := by
  funext q
  change table (q.map id) = table q
  rw [Law.map_id]

namespace Layout

variable (L : Layout d a n) {E : Encoding d} {b : Bit}

theorem map_side (h : ∀ y, L.color y = parity (E y) + b) (i : Bit) :
    (L.side i).map E.toEquiv = parityLaw d (i+b) := by
  ext z
  rw [Law.map_equiv, L.side_apply, h, parityLaw_apply L.positive]
  change (if parity (E (E.symm z)) + b = i then _ else _) = _
  rw [E.apply_symm_apply]
  have he : ∀ x i b : Bit, x + b = i ↔ x = i + b := by decide
  simp only [he]

theorem reported_shift (h : ∀ y, L.color y = parity (E y) + b)
    {q q' : Law (Word d)} (he : reported E q = reported E q') :
    ∃ t, Shift q q' (L.side 0) (L.side 1) t := by
  unfold reported at he
  let t := (θ (q'.map E.toEquiv)).val - (θ (q.map E.toEquiv)).val
  have hm (y) : q' y - q y = t *
      (parityLaw d 1 (E y) - parityLaw d 0 (E y)) := by
    simpa only [Law.map_equiv, Equiv.symm_apply_apply, t]
      using table_shift L.positive he (E.toEquiv y)
  have hs (i y) : L.side i y = parityLaw d (i+b) (E y) := by
    have hi := congrArg (fun p : Law (Word d) => p (E.toEquiv y)) (L.map_side h i)
    simpa only [Law.map_equiv, Equiv.symm_apply_apply] using hi
  rcases bit_cases b with rfl | rfl
  · exact ⟨t, fun y => by rw [hs, hs, add_zero, add_zero, hm]⟩
  · exact ⟨-t, fun y => by rw [hs, hs, bit_double, zero_add, hm]; ring⟩

theorem reported_line (h : ∀ y, L.color y = parity (E y) + b) (τ : Prob) :
    reported E (L.side 0) = reported E ((L.side 0).mix (L.side 1) τ) := by
  unfold reported
  rw [Law.map_mix, L.map_side h, L.map_side h]
  funext i
  apply Eq.symm
  apply table_mix
  funext y
  rw [parityLaw_table L.positive, parityLaw_table L.positive]

theorem original_sides (h : ∀ y, L.color y = parity y) (i : Bit) :
    L.side i = parityLaw d i := by
  ext y
  rw [L.side_apply, h, parityLaw_apply L.positive]

/-- Turn the sharp upper estimate and the common coupling into an attained maximum. -/
theorem sharp (report : Law (Word d) → R)
    (hs : ∀ q q', report q = report q' → ∃ t, Shift q q' (L.side 0) (L.side 1) t)
    (hl : ∀ t, report (L.side 0) = report ((L.side 0).mix (L.side 1) t))
    (c : Cost) (τ : Prob) :
    IsGreatest (gaps report c τ) (τ.val * loss n) := by
  constructor
  · obtain ⟨p,hp⟩ := L.common_control
    refine ⟨p, L.side 0, (L.side 0).mix (L.side 1) τ, hl τ, ?_, ?_⟩
    · exact ((Shift.from_left _ _ τ).tv_eq L.side_disjoint).trans (abs_of_nonneg τ.2.1)
    · have hz : F c p (L.side 0) = 0 := by simpa using hp c 0
      rw [hp, hz, sub_zero, abs_of_nonneg (mul_nonneg τ.2.1 (loss_nonneg n))]
  · rintro _ ⟨p, q, q', he, ht, rfl⟩
    obtain ⟨t,hm⟩ := hs q q' he
    rw [← ht]
    exact L.upper c p q q' hm

end Layout

/-- Corollary 4. The active dimension is determined by the two sizes of the
linear parity mask on prefixes. -/
theorem corollary4 (hd : 1 ≤ d) (E : Encoding d) (c : Cost) (τ : Prob) :
    IsGreatest (gaps (reported E) c τ) (τ.val * loss (dimension E)) ∧
    τ.val * Λ d ≤ τ.val * loss (dimension E) := by
  obtain ⟨a,L,b,h⟩ := recoded_layout E hd
  exact ⟨L.sharp _ (fun _ _ he => L.reported_shift h he) (L.reported_line h) c τ,
    mul_le_mul_of_nonneg_left (original_minimizes E) τ.2.1⟩

/-- Equation (2) of Theorem 1. -/
theorem theorem1_max (hd : 1 ≤ d) (c : Cost) (τ : Prob) :
    IsGreatest (gaps (@table d) c τ) (τ.val * Λ d) := by
  simpa only [reported_original, original_dimension, Λ]
    using (corollary4 hd (original d) c τ).1

/-- Constructive data behind equation (3), retaining the finite uniform seed.
The same data are used for the population lower bound. -/
theorem original_construction (hd : 1 ≤ d) :
    ∃ a, ∃ A : Construction d (Seed a (d/2)),
      Fintype.card (Seed a (d/2)) = N d ∧ A.q₀ = parityLaw d 0 ∧ A.q₁ = parityLaw d 1 ∧
      A.rate = Λ d := by
  obtain ⟨a,L,h⟩ := original_layout hd
  obtain ⟨A,h₀,h₁,hr⟩ := L.extremizer
  exact ⟨a,A,L.seed_card,h₀.trans (L.original_sides h _),h₁.trans (L.original_sides h _),hr⟩

/-- Equation (3). The control law is chosen before the cost and mixing weight. -/
theorem theorem1_family (hd : 1 ≤ d) :
    ∃ p : Law (Word d), ∀ c : Cost, ∀ τ : Prob,
      F c p ((parityLaw d 0).mix (parityLaw d 1) τ) = τ.val * Λ d := by
  obtain ⟨_,A,_,h₀,h₁,hr⟩ := original_construction hd
  exact ⟨A.p, fun c t => by rw [← h₀, ← h₁, ← hr, A.attain]⟩

theorem theorem1 (hd : 1 ≤ d) :
    (∀ c : Cost, ∀ τ : Prob, IsGreatest (gaps (@table d) c τ) (τ.val * Λ d)) ∧
    (∃ p : Law (Word d), ∀ c : Cost, ∀ τ : Prob,
      F c p ((parityLaw d 0).mix (parityLaw d 1) τ) = τ.val * Λ d) :=
  ⟨theorem1_max hd, theorem1_family hd⟩

/-- Uniformly valid Lipschitz estimate for arbitrary completions, used in section 6. -/
theorem F_lipschitz (hd : 1 ≤ d) (c : Cost) (p : Law (Word d))
    {q q' : Law (Word d)} (he : table q = table q') :
    |F c p q' - F c p q| ≤ Λ d * |(θ q').val - (θ q).val| := by
  let τ : Prob := ⟨tv q q', tv_nonneg q q', tv_le_one q q'⟩
  have hu := (theorem1_max hd c τ).2 (show |F c p q' - F c p q| ∈ gaps (@table d) c τ from
    ⟨p,q,q',he,rfl,rfl⟩)
  rw [← table_tv hd he, mul_comm]
  exact hu

/-- All columns of every deletion table of the least-favorable line are uniform. -/
theorem uniform_reports (hd : 1 ≤ d) (t : Prob) :
    table ((parityLaw d 0).mix (parityLaw d 1) t) = fun _ _ => (N d : ℝ)⁻¹ := by
  rw [← shift_table (Shift.from_left _ _ t) hd]
  exact funext fun i => funext fun x => parityLaw_table hd 0 i x

end FirstBatch.III
