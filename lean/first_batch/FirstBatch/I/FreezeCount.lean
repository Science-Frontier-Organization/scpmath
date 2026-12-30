import FirstBatch.I.FreezePad

namespace FirstBatch.I.Freeze
open Phase6B Phase6B.Semantic Phase6B.Mix Phase6B.Eight Phase6B.Segments
open Phase6B.Windows Phase6B.Seeds Phase6B.Triangle Phase6B.Frequency Phase6B.Volume
open Phase6B.Boolean Phase6B.Explicit Phase7B
noncomputable section

open Finset Classical

variable {m b K r u : ℕ} {Q : Type} {F : Word (Fin m) → Prop}
    {G : Graph (Fin m) Q} {s R : Finset (Fin m)}

def fibre (G : Graph (Fin m) Q) {s : Finset (Fin m)} (v : Word s) :=
  univ.filter (NoRepeat (graph G v))

def group (G : Graph (Fin m) Q) (s : Finset (Fin m)) : Finset (Word (Fin m)) :=
  univ.biUnion fun v : Word s => (fibre G v).image (embed v)

theorem fibre_bound (v : Word s) (se : Sensitive F) (rf : RectFree F r)
    (rel : Reliable G F) (qs : List Q) (pool : ∀ q, q ∈ qs)
    (big : 100 ≤ b) (hr : r ≤ 2^(Volume.gap*b))
    (ln : Fintype.card (Left s) = block*b) :
    (fibre G v).card ≤ qs.length^7 * 2^(block*b-b+4) := by
  let ls := (univ : Finset (Left s)).toList
  have len : ls.length = block*b := by simp [ls,ln]
  have h := no_repeat_bound big hr (nodup_toList _) (fun i => by simp) len
    (sensitive se v) (grid rf v) (sound rel v) qs pool (fibre G v).toList
    (nodup_toList _) (fun _ hx => (mem_filter.mp (mem_toList.mp hx)).2)
  simpa only [length_toList] using h

theorem group_bound (R : Finset (Fin m)) (se : Sensitive F) (rf : RectFree F r)
    (rel : Reliable G F) (qs : List Q) (pool : ∀ q, q ∈ qs)
    (big : 100 ≤ chunks R) (hr : r ≤ 2^(Volume.gap*chunks R)) :
    (group G (fixed R)).card ≤ qs.length^7 * 2^(m-chunks R+4) := by
  have h := card_biUnion_le_card_mul univ
    (fun v : Word (fixed R) => (fibre G v).image (embed v))
    _ (fun v _ => card_image_le.trans (fibre_bound v se rf rel qs pool big hr (free_size R)))
  rw [card_univ,values,mul_left_comm,←pow_add] at h
  have a := (padded R).2
  have c : chunks R ≤ block * chunks R := Nat.le_mul_of_pos_left _ (by decide : 0 < block)
  rwa [show (fixed R).card + (block * chunks R - chunks R + 4) = m - chunks R + 4
    by omega] at h

theorem locate {x : Word (Fin m)} (h : Cheap G K x) :
    ∃ R ∈ records m K, x ∈ group G (fixed R) := by
  obtain ⟨t,w,b⟩ := h
  let R := (repeated t).toFinset
  refine ⟨R,mem_records.mpr ?_,?_⟩
  · unfold R
    rw [List.toFinset_card_of_nodup (repeated_nd _)]
    exact b
  · have inc : ∀ i ∈ repeated t, i ∈ fixed R :=
      fun i hi => mem_union.mpr (.inl (List.mem_toFinset.mpr hi))
    obtain ⟨z,r,nd,_⟩ := delete_frozen w inc
    exact mem_biUnion.mpr ⟨front _ x,mem_univ _,mem_image.mpr
      ⟨back _ x,mem_filter.mpr ⟨mem_univ _,z,r,nd⟩,rebuild _ _⟩⟩

/-- Pay for the frozen values and the free assignments together. The
powers of two for the former cancel exactly against the decrease in
dimension in Lemma 15. -/
theorem frozen_slice {F : Word (Fin (width u)) → Prop}
    {G : Graph (Fin (width u)) Q} (hu : 2 ≤ u)
    (se : Sensitive F) (rf : RectFree F side) (rel : Reliable G F)
    (qs : List Q) (pool : ∀ q, q ∈ qs) (small : qs.length ≤ 2^(4*u))
    (cost_bound : volume (width u) K * 2^K ≤ 2^(8*u)) (hk : K ≤ 8*u) :
    (Phase6B.Semantic.select (allBits (width u)) (Cheap G K)).length ≤
      2^(width u-(27*u-4)) := by
  let xs := Phase6B.Semantic.select (allBits (width u)) (Cheap G K)
  have nd : xs.Nodup := sel_nd (bit_nd _) _
  rw [← List.toFinset_card_of_nodup nd]
  have h : xs.toFinset ⊆ (records (width u) K).biUnion fun R => group G (fixed R) := by
    intro x hx
    exact mem_biUnion.mpr (locate (sel_mem.mp (List.mem_toFinset.mp hx)).2)
  have cap := card_biUnion_le_card_mul (records (width u) K) (fun R => group G (fixed R))
    ((2^(4*u))^7 * 2^(width u-63*u+4)) (by
      intro R hR
      obtain ⟨_,ch,large,rate⟩ := lower_chunks hu ((mem_records.mp hR).trans hk)
      exact (group_bound R se rf rel qs pool (by omega) rate).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_left small _)
          (Nat.pow_le_pow_right (by decide) (by omega))))
  have num : (records (width u) K).card ≤ 2^(8*u) :=
    (record_count ..).trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos K)).trans cost_bound)
  refine (card_le_card h).trans (cap.trans ((Nat.mul_le_mul_right _ num).trans ?_))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width block; omega)

#print axioms group_bound
#print axioms frozen_slice
end
end FirstBatch.I.Freeze
