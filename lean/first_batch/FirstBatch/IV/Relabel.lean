import FirstBatch.IV.Bits
import FirstBatch.IV.Collections

/-! # Relabelling finite interval models and product laws -/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι κ : Type*} [DecidableEq κ] {e : ι → κ} {A S T : Finset ι}

lemma mem_image_inj (he : Set.InjOn e A) (hS : S ⊆ A) {i : ι} (hi : i ∈ A) :
    e i ∈ S.image e ↔ i ∈ S := by
  refine ⟨fun h => ?_, mem_image_of_mem e⟩
  obtain ⟨j,hj,hij⟩ := mem_image.mp h
  rwa [← he (hS hj) hi hij]

lemma image_inj_sub (he : Set.InjOn e A) (hS : S ⊆ A) (hT : T ⊆ A)
    (h : S.image e = T.image e) : S = T := by
  ext i
  by_cases hi : i ∈ A
  · rw [← mem_image_inj he hS hi, h, mem_image_inj he hT hi]
  · exact iff_of_false (fun h => hi (hS h)) fun h => hi (hT h)

theorem countPacks_image {R : ι → ι → Prop} {Q : κ → κ → Prop}
    (he : Set.InjOn e A)
    (hq : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (R i j ↔ Q (e i) (e j))) :
    countPacks R A = countPacks Q (A.image e) := by
  apply card_bij (fun S _ => S.image e)
  · intro S hS
    obtain ⟨hs,hr⟩ := mem_packs.mp hS
    refine mem_packs.mpr ⟨image_subset_image hs,?_⟩
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hn := ne_of_apply_ne e hxy
    exact (hq i (hs hi) j (hs hj) hn).mp (hr hi hj hn)
  · intro S hS T hT
    exact image_inj_sub he (mem_packs.mp hS).1 (mem_packs.mp hT).1
  · intro T hT
    obtain ⟨ht,hq'⟩ := mem_packs.mp hT
    obtain ⟨S,hs,rfl⟩ := subset_image_iff.mp ht
    refine ⟨S,mem_packs.mpr ⟨hs,?_⟩,rfl⟩
    intro i hi j hj hn
    exact (hq i (hs hi) j (hs hj) hn).mpr
      (hq' (mem_image_of_mem e hi) (mem_image_of_mem e hj)
        (fun h => hn (he (hs hi) (hs hj) h)))

variable [DecidableEq ι]

lemma bitMass_image {p : Chances ι} {q : Chances κ}
    (he : Set.InjOn e A) (hp : ∀ i ∈ A, p i = q (e i)) (hs : S ⊆ A) :
    bitMass q (A.image e) (S.image e) = bitMass p A S := by
  unfold bitMass
  rw [prod_image he]
  refine prod_congr rfl fun i hi => ?_
  simp only [mem_image_inj he hs hi,hp i hi]

theorem avg_bits_image {p : Chances ι} {q : Chances κ}
    (he : Set.InjOn e A) (hp : ∀ i ∈ A, p i = q (e i))
    (f : Finset κ → ℝ) :
    (bits p A).avg (fun S => f (S.image e)) = (bits q (A.image e)).avg f := by
  apply sum_bij (fun S _ => S.image e)
  · intro S hS
    exact (bits_atoms q).mpr (image_subset_image ((bits_atoms p).mp hS))
  · intro S hS T hT
    exact image_inj_sub he ((bits_atoms p).mp hS) ((bits_atoms p).mp hT)
  · intro T hT
    obtain ⟨S,hs,rfl⟩ := subset_image_iff.mp ((bits_atoms q).mp hT)
    exact ⟨S,(bits_atoms p).mpr hs,rfl⟩
  · intro S hS
    exact congrArg (· * f (S.image e)) (bitMass_image he hp ((bits_atoms p).mp hS)).symm

end
end FirstBatch.IV
