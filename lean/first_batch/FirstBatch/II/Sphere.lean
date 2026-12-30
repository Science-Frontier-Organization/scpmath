import FirstBatch.II.Random
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Finset

/-!
# Random access upper bound, part I

Sphere counts and the exact probability with which a uniform point on
a Hamming sphere changes any one coordinate.
-/

namespace FirstBatch.II
open Finset
noncomputable section
variable {k t : ℕ}

def flip (x : Bits k) (s : Finset (Fin k)) : Bits k :=
  fun i => if i ∈ s then !(x i) else x i

theorem flip_err (x : Bits k) (s : Finset (Fin k)) (i : Fin k) :
    err (flip x s i) (x i) = if i ∈ s then 1 else 0 := by
  unfold flip err
  by_cases h : i ∈ s <;> cases x i <;> simp [h]

def flipEmb (x : Bits k) : Finset (Fin k) ↪ Bits k where
  toFun := flip x
  inj' := by
    intro s t h
    ext i
    have e := congrArg (fun z => err (z i) (x i)) h
    simp only [flip_err] at e
    by_cases h' : i ∈ s <;> by_cases h'' : i ∈ t <;> simp_all

def sphere (x : Bits k) (t : ℕ) : Finset (Bits k) :=
  (powersetCard t univ).map (flipEmb x)

@[simp] theorem sphere_size (x : Bits k) (t : ℕ) :
    (sphere x t).card = k.choose t := by
  simp [sphere,card_powersetCard]

theorem sphere_symm (x : Bits k) (t : ℕ) (i j : Fin k) :
    (∑ z ∈ sphere x t, err (z i) (x i)) = ∑ z ∈ sphere x t, err (z j) (x j) := by
  unfold sphere
  rw [sum_map,sum_map]
  refine sum_equiv (Equiv.swap i j).finsetCongr ?_ ?_
  · intro s
    simp [Equiv.finsetCongr_apply]
  · intro s _
    simp [flipEmb,flip_err,Equiv.finsetCongr_apply,mem_map_equiv]

theorem total_sphere_err (x : Bits k) {z : Bits k} (h : z ∈ sphere x t) :
    (∑ i, err (z i) (x i)) = (t : ℝ) := by
  obtain ⟨s,hs,rfl⟩ := mem_map.mp h
  have he := (mem_powersetCard.mp hs).2
  simp [flipEmb,flip_err,sum_boole,he]

theorem sphere_coordinate (x : Bits k) (t : ℕ) (i : Fin k) :
    (k : ℝ) * (∑ z ∈ sphere x t, err (z i) (x i)) = (k.choose t : ℝ) * t := by
  calc
    _ = ∑ _j : Fin k, ∑ z ∈ sphere x t, err (z i) (x i) := by simp
    _ = ∑ j : Fin k, ∑ z ∈ sphere x t, err (z j) (x j) :=
      sum_congr rfl fun j _ => sphere_symm x t i j
    _ = ∑ z ∈ sphere x t, ∑ j, err (z j) (x j) := sum_comm
    _ = ∑ _z ∈ sphere x t, (t : ℝ) := sum_congr rfl fun _ hz => total_sphere_err _ hz
    _ = _ := by simp

variable {M : Type} [Fintype M]

def Law.onSet (s : Finset M) (h : s.Nonempty) : Law M := by
  classical
  have hp : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  refine ⟨fun m => if m ∈ s then (s.card : ℝ)⁻¹ else 0,?_,?_⟩
  · intro m
    dsimp
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [← sum_filter]
    simpa using mul_inv_cancel₀ hp

theorem Law.onSet_mean (s : Finset M) (h : s.Nonempty) (f : M → ℝ) :
    (Law.onSet s h).mean f = (s.card : ℝ)⁻¹ * ∑ m ∈ s, f m := by
  classical
  unfold Law.mean Law.onSet
  simp only [ite_mul,zero_mul,← sum_filter]
  simp [Finset.mul_sum]

end
end FirstBatch.II
