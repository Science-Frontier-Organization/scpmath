import FirstBatch.IV.PPPAddPoint
import Mathlib.Data.Finset.Sigma

/-! # Collections of fixed cardinality. Remove the unique last interval -/

namespace FirstBatch.IV.Poisson.AddOne.Series
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

def family (k : ℕ) (t : ℝ) (C : Cloud) : Finset Cloud :=
  (packs pairwiseFit (windowPoints 0 t C)).filter fun S => S.card = k

def coeff (k : ℕ) (t : ℝ) (C : Cloud) := (family k t C).card

variable {k : ℕ} {t : ℝ} {C S : Cloud} {z : Plane}

lemma mem_family : S ∈ family k t C ↔
    S ⊆ windowPoints 0 t C ∧ (S : Set Plane).Pairwise pairwiseFit ∧ S.card = k := by
  simp [family,and_assoc]

lemma coeff_zero (t : ℝ) (C : Cloud) : coeff 0 t C = 1 := by
  have he : family 0 t C = {∅} := by
    ext S
    simp [mem_family]
    exact ⟨fun h => h.2.2,fun h => by simp [h]⟩
  rw [coeff,he,card_singleton]

lemma earlier (hw : z ∈ windowPoints 0 t C) (hs : S ∈ family k z.1 C) : z ∉ S := by
  intro hz
  exact (not_le.mpr (mem_filter.mp hw).2.2.1)
    (mem_filter.mp ((mem_family.mp hs).1 hz)).2.2.2

lemma append_last (hw : z ∈ windowPoints 0 t C) (hs : S ∈ family k z.1 C) :
    insert z S ∈ family (k+1) t C := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_family.mp hs
  have hz := mem_filter.mp hw
  refine mem_family.mpr ⟨insert_subset hw ?_,?_,by rw [card_insert_of_not_mem (earlier hw hs),h₃]⟩
  · intro p hp
    obtain ⟨hc,ha,hb,hd⟩ := mem_filter.mp (h₁ hp)
    exact mem_filter.mpr ⟨hc,ha,hb,hd.trans (hz.2.2.1.le.trans hz.2.2.2)⟩
  · intro p hp q hq hpq
    rcases mem_insert.mp hp with rfl|hp' <;> rcases mem_insert.mp hq with rfl|hq'
    · exact (hpq rfl).elim
    · exact Or.inr (mem_filter.mp (h₁ hq')).2.2.2
    · exact Or.inl (mem_filter.mp (h₁ hp')).2.2.2
    · exact h₂ hp' hq' hpq

lemma remove_last (hs : S ∈ family (k+1) t C) :
    ∃ z ∈ windowPoints 0 t C, S.erase z ∈ family k z.1 C ∧ insert z (S.erase z) = S := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_family.mp hs
  obtain ⟨p,hp,hm⟩ := S.exists_max_image Prod.snd (card_pos.mp (by omega))
  refine ⟨p,h₁ hp,mem_family.mpr ⟨?_,h₂.mono (by simp),?_⟩,insert_erase hp⟩
  · intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    obtain ⟨hc,ha,hb,_⟩ := mem_filter.mp (h₁ hq)
    have hq' : q.2 ≤ p.2 := hm q hq
    exact mem_filter.mpr ⟨hc,ha,hb,(h₂ hq hp hne).resolve_right
      (not_le.mpr (hb.trans_le hq'))⟩
  · rw [card_erase_of_mem hp,h₃,Nat.add_sub_cancel]

lemma last_unique {w : Plane} {U : Cloud} (hz : z ∈ windowPoints 0 t C)
    (hs : S ∈ family k z.1 C) (hu : U ∈ family k w.1 C) (he : insert z S = insert w U) :
    z = w := by
  by_contra hn
  have hz' : z ∈ U := (mem_insert.mp (show z ∈ insert w U by rw [← he]; simp)).resolve_left hn
  have hw' : w ∈ S := (mem_insert.mp (show w ∈ insert z S by rw [he]; simp)).resolve_left (Ne.symm hn)
  have a := (mem_filter.mp ((mem_family.mp hu).1 hz')).2
  have b := (mem_filter.mp ((mem_family.mp hs).1 hw')).2
  exact (not_le.mpr (mem_filter.mp hz).2.2.1) (a.2.2.trans (b.2.1.le.trans b.2.2))

theorem coeff_step (k : ℕ) (t : ℝ) (C : Cloud) :
    coeff (k+1) t C = ∑ z ∈ windowPoints 0 t C, coeff k z.1 C := by
  unfold coeff
  rw [← card_sigma]
  symm
  refine card_bij (fun v _ => insert v.1 v.2) ?_ ?_ ?_
  · intro v hv
    exact append_last (mem_sigma.mp hv).1 (mem_sigma.mp hv).2
  · rintro ⟨z,S⟩ hz ⟨w,U⟩ hw he
    obtain ⟨hz,hs⟩ := mem_sigma.mp hz
    obtain ⟨hw,hu⟩ := mem_sigma.mp hw
    have he' : insert z S = insert w U := he
    obtain rfl := last_unique hz hs hu he'
    have hsu : S = U := by
      simpa [earlier hz hs,earlier hw hu] using congrArg (fun R : Cloud => R.erase z) he'
    rw [hsu]
  · intro S hs
    obtain ⟨z,hz,ht,he⟩ := remove_last hs
    exact ⟨⟨z,S.erase z⟩,mem_sigma.mpr ⟨hz,ht⟩,he⟩

lemma coeff_insert (k : ℕ) (C : Cloud) (hz : z.1 < z.2) :
    coeff k z.1 (insert z C) = coeff k z.1 C := by
  have he : windowPoints 0 z.1 (insert z C) = windowPoints 0 z.1 C := by
    rw [windowPoints,windowPoints,filter_insert,if_neg (fun h => (not_le.mpr hz) h.2.2)]
  rw [coeff,coeff,family,family,he]

lemma coeff_le (k : ℕ) (t : ℝ) (C : Cloud) : coeff k t C ≤ number 0 t C :=
  card_le_card (filter_subset _ _)

end
end FirstBatch.IV.Poisson.AddOne.Series
