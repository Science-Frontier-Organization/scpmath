import FirstBatch.IV.AppendixWindowGeometry
import FirstBatch.IV.Sampling

/-! # Appendix C.1. Exact independent trials for every row and every slot -/

namespace FirstBatch.IV.Windows.Halves
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {b i : ℕ} {S T : Finset ℕ}

def noneHit (b : ℕ) (S T : Finset ℕ) : Set (Sample b) :=
  {ω | ∀ i ∈ T, ∀ a, (ω (i-1,a)).val ∉ S}

lemma none_measurable (b : ℕ) (S T : Finset ℕ) : MeasurableSet (noneHit b S T) := by
  apply finite_observable ((T.image (·-1)) ×ˢ univ)
  intro ω hω v he i hi a
  rw [← he (i-1,a) (mem_product.mpr ⟨mem_image.mpr ⟨_,hi,rfl⟩,mem_univ _⟩)]
  exact hω i hi a

lemma slot_rate (hi : 0 < i) (hS : ∀ j ∈ S, j < i) (k : Fin b) :
    (slotMeasure (i-1,k)).real {z | z.val ∈ S} = (S.card:ℝ)/i := by
  let V : Finset (Fin (i-1+1)) := univ.filter (fun z => z.val ∈ S)
  have he : V.card = S.card := by
    refine card_bij (fun z _ => z.val) (fun _ hz => (mem_filter.mp hz).2)
      (fun _ _ _ _ e => Fin.ext e) ?_
    intro j hj
    exact ⟨⟨j,by have := hS j hj; omega⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have hm : (↑V : Set (Fin (i-1+1))) = {z | z.val ∈ S} := by
    ext z
    simp [V]
  change (slotMeasure (i-1,k)).real {z : Fin (i-1+1) | z.val ∈ S} = _
  rw [← hm,Measure.real,slotMeasure,PMF.toMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,sum_const,nsmul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,he,div_eq_mul_inv]
  rw [show i-1+1 = i by omega]

lemma none_rate (b : ℕ) (hi : ∀ i ∈ T, 0 < i) (hS : ∀ i ∈ T, ∀ j ∈ S, j < i) :
    (pointerLaw b).real (noneHit b S T) = ∏ i ∈ T, (1 - (S.card:ℝ)/i)^b := by
  let f : ℕ × Fin b → ℕ × Fin b := fun q => (q.1-1,q.2)
  let W := T ×ˢ (univ : Finset (Fin b))
  let t : ∀ q : ℕ × Fin b, Set (Fin (q.1+1)) := fun _ => {z | z.val ∈ S}ᶜ
  have h : noneHit b S T = Set.pi (↑(W.image f)) t := by
    ext ω
    simp [Set.mem_pi,noneHit,W,f,t]
    constructor
    · rintro hh _ a x hx rfl
      exact hh x hx a
    · exact fun hh x hx a => hh _ a x hx rfl
  have inj : Set.InjOn f W := by
    rintro ⟨x,a⟩ hx ⟨y,c⟩ hy hxy
    have hp := hi x (mem_product.mp hx).1
    have hq := hi y (mem_product.mp hy).1
    simp only [f,Prod.mk.injEq] at hxy ⊢
    exact ⟨by omega,hxy.2⟩
  rw [Measure.real,h,pointer_box,ENNReal.toReal_prod,prod_image inj,prod_product]
  apply prod_congr rfl
  intro j hj
  have he (k : Fin b) : (slotMeasure (f (j,k))).real (t (f (j,k))) = 1-(S.card:ℝ)/j := by
    change (slotMeasure (j-1,k)).real {z | z.val ∈ S}ᶜ = _
    rw [measureReal_compl (Set.to_countable _).measurableSet,slot_rate (hi j hj) (hS j hj)]
    simp [Measure.real]
  simp only [Measure.real] at he
  simp only [he,prod_const,card_univ,Fintype.card_fin]

def rowHit (b : ℕ) (S : Finset ℕ) (i : ℕ) := (noneHit b S {i})ᶜ

lemma hit_rate (b : ℕ) (hi : 0 < i) (hS : ∀ j ∈ S, j < i) :
    (pointerLaw b).real (rowHit b S i) = 1 - (1 - (S.card:ℝ)/i)^b := by
  rw [rowHit,measureReal_compl (none_measurable ..),
    none_rate b (T := {i}) (by simpa) (by simpa),prod_singleton]
  simp [Measure.real]

lemma hit_range (hi : 0 < i) (hS : ∀ j ∈ S, j < i) :
    (S.card:ℝ)/i ≤ 1 := by
  apply (div_le_one (by positivity : (0:ℝ) < i)).mpr
  have h := card_le_card (show S ⊆ range i from fun j hj => mem_range.mpr (hS j hj))
  rw [card_range] at h
  exact_mod_cast h

end
end FirstBatch.IV.Windows.Halves
