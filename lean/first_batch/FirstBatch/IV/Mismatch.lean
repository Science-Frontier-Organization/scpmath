import FirstBatch.IV.NestedRaster
import FirstBatch.IV.CouplingBound

/-! # Uniform moments of the simultaneous refinement error -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Grid
noncomputable section

variable {M N q : ℕ}

def mismatchBound (k : ℕ) :=
  ClockGrid.combine k ((1+(k:ℝ))^k) ((4 + 4*(k:ℝ)*(2*2) + 4*(k:ℝ)^2)^k)

lemma mismatchBound_nonneg (k : ℕ) : 0 ≤ mismatchBound k := by
  unfold mismatchBound ClockGrid.combine
  positivity

theorem mismatch_moment (hq : 0 < q) (hM : 0 < M) (h : N^3 ≤ M) (k : ℕ) :
    (law (M*q) N).avg (fun S => mismatch q S ^ k) ≤ mismatchBound k := by
  let A := window 0 (N*(M*q))
  have hd : ∑ i ∈ diagonal (group q) A, (base (M*q) i:ℝ) ≤ 1 :=
    (diagonal_refine hq hM N).trans
      ((div_le_one (by positivity)).mpr (by exact_mod_cast cube_le h))
  have hdn : 0 ≤ ∑ i ∈ diagonal (group q) A, (base (M*q) i:ℝ) :=
    sum_nonneg fun i _ => (base (M*q) i).property.1
  have hd' : (law (M*q) N).avg
      (fun S => ((diagonal (group q) S).card:ℝ)^k) ≤ (1+(k:ℝ))^k :=
    (diagonal_moment _ A _ k).trans (pow_le_pow_left₀
      (add_nonneg hdn (Nat.cast_nonneg k)) (add_le_add hd le_rfl) _)
  have h₁ (i) (hi : i ∈ range (N*M)) :
      intensity (ends (group q)) (base (M*q)) A i ≤ 2 := by
    refine (intensity_refine hq M N i hi).trans ?_
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact cube_le h
  have h₂ : ∑ i ∈ range (N*M), (intensity (ends (group q)) (base (M*q)) A i)^2 ≤ 4 := by
    refine (intensity_sq_refine hq hM N).trans ?_
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact_mod_cast h
  have h₃ := endpoint_moment (ends (group q)) (base (M*q)) A
    (ends_subset _ (fun _ hi => group_lt hq hi) (Subset.refl _))
    (fun e _ => ends_card _ e) (by norm_num) h₁ h₂ k
  exact ClockGrid.moment_add (fun S => Nat.cast_nonneg (diagonal (group q) S).card)
    (fun S => show 0 ≤ collisions (touch (ends (group q))) S from Nat.cast_nonneg _) hd' h₃

end
end FirstBatch.IV.Grid
