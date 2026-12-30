import FirstBatch.III.Main

/-!
# Common translations of control and treatment paths (§§4.1, 5.1)

The transformation is simultaneous. It preserves every conflict stage,
transports whole couplings and keeps the observed deletion constraints.
In the reported coordinates an odd translation exchanges the parity laws.
-/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d k m : ℕ}

/-- Translate a binary word by adding a prescribed mask in both arms. -/
def shiftWord (z : Word d) : Word d ≃ Word d where
  toFun x := x + z
  invFun x := x + z
  left_inv x := word_twice x z
  right_inv x := word_twice x z

theorem prev_add (a : Bit) (x z : Word d) (i : Fin d) :
    prev a (x+z) i = prev a x i + prev 0 z i := by
  have e := congrFun (prepend_add a 0 x z) i.castSucc
  simpa only [Pi.add_apply, add_zero, prev] using e.symm

theorem conflicts_add (x y z : Word d) :
    conflicts (x+z) (y+z) = conflicts x y := by
  ext i
  simp only [conflicts, mem_filter, prev_add, add_left_inj, Pi.add_apply, Ne]

@[simp] theorem r_add_both (x y z : Word d) : r (x+z) (y+z) = r x y := by
  rw [r,conflicts_add,r]

theorem r_flip_both (x y : Word d) (i : Fin d) :
    r (flip x i) (flip y i) = r x y := r_add_both x y (unit i)

namespace Law

def translated (p : Law (Word d)) (z : Word d) := p.map (shiftWord z)

theorem translated_apply (p : Law (Word d)) (z x : Word d) :
    p.translated z x = p (x+z) := p.map_equiv (shiftWord z) x

@[simp] theorem translated_twice (p : Law (Word d)) (z : Word d) :
    (p.translated z).translated z = p := by
  ext x
  rw [translated_apply,translated_apply,word_twice]

theorem translated_report (p : Law (Word d)) (E : Encoding d) (z : Word d) :
    (p.translated z).map E.toEquiv = (p.map E.toEquiv).translated (E z) := by
  unfold translated
  rw [map_map,map_map]
  congr 1
  funext x
  exact E.map_add x z

end Law

variable {p q q' : Law (Word d)}

theorem translated_coupling {w : Law (Word d × Word d)} (h : Coupling p q w)
    (c : Cost) (z : Word d) :
    ∃ v, Coupling (p.translated z) (q.translated z) v ∧ v.mean c.fare = w.mean c.fare := by
  let a := fun i : Word d × Word d => i.1 + z
  let b := fun i : Word d × Word d => i.2 + z
  refine ⟨w.map (fun i => (a i,b i)),?_,?_⟩
  · have hh := Coupling.map w a b
    have ha : w.map a = p.translated z := by
      rw [← h.1,Law.translated,Law.map_map]
      rfl
    have hb : w.map b = q.translated z := by
      rw [← h.2,Law.translated,Law.map_map]
      rfl
    rwa [ha,hb] at hh
  · rw [Law.mean_map]
    simp only [a,b,Cost.fare,r_add_both]
    rfl

theorem F_translated (c : Cost) (p q : Law (Word d)) (z : Word d) :
    F c (p.translated z) (q.translated z) = F c p q := by
  have one (u v : Law (Word d)) : F c (u.translated z) (v.translated z) ≤ F c u v := by
    obtain ⟨w,hw,e,_⟩ := optimal c.fare u v
    obtain ⟨s,hs,g⟩ := translated_coupling hw c z
    exact (transport_le c.fare hs).trans_eq (g.trans e)
  exact le_antisymm (one p q) (by simpa using one (p.translated z) (q.translated z))

theorem tv_translated (p q : Law (Word d)) (z : Word d) :
    tv (p.translated z) (q.translated z) = tv p q := by
  simp only [tv,Law.translated_apply]
  exact congrArg (fun v : ℝ => v/2) (Equiv.sum_comp (shiftWord z) (fun x => |q x - p x|))

theorem table_translated (p : Law (Word d)) (z : Word d) (i : Fin d) (x : Word d) :
    table (p.translated z) i x = table p i (x+z) := by
  rw [table,Law.translated_apply,Law.translated_apply,table,flip,flip,add_right_comm]

theorem reported_translated {E : Encoding d} (h : reported E q = reported E q') (z : Word d) :
    reported E (q.translated z) = reported E (q'.translated z) := by
  funext i x
  rw [reported,reported,Law.translated_report,Law.translated_report,
      table_translated,table_translated]
  exact congrFun (congrFun h i) _

theorem translated_parity (hd : 0 < d) (z : Word d) (b : Bit) :
    (parityLaw d b).translated z = parityLaw d (b + parity z) := by
  ext x
  rw [Law.translated_apply,parityLaw_apply hd,parityLaw_apply hd,parity_add]
  have eq : parity x + parity z = b ↔ parity x = b + parity z := by
    constructor <;> intro e
    · rw [← e,bit_twice]
    · rw [e,bit_twice]
  simp only [eq]

/-- Odd reported parity reverses the signed displacement in (7). -/
theorem translated_sign {E : Encoding d} (hd : 0 < d) (z : Word d)
    (ho : parity (E z) = 1) {a : ℝ}
    (h : Shift (q.map E.toEquiv) (q'.map E.toEquiv) (parityLaw d 0) (parityLaw d 1) a) :
    Shift ((q.translated z).map E.toEquiv) ((q'.translated z).map E.toEquiv)
      (parityLaw d 0) (parityLaw d 1) (-a) := by
  have e : Shift ((q.map E.toEquiv).translated (E z)) ((q'.map E.toEquiv).translated (E z))
      ((parityLaw d 0).translated (E z)) ((parityLaw d 1).translated (E z)) a :=
    h.map (shiftWord (E z))
  rw [translated_parity hd,translated_parity hd,ho,zero_add,bit_double] at e
  rw [Law.translated_report,Law.translated_report]
  intro x
  rw [e x,neg_mul,← mul_neg,neg_sub]

/-- Starting with equal reports and a choice of order of the two treatment
laws, orient the difference as in (7) while retaining both transport values.
In the original basis the optional translation flips a single coordinate. -/
theorem orient_reports (hd : 0 < d) (E : Encoding d) (p q q' : Law (Word d))
    (h : reported E q = reported E q') (i : Fin d) :
    ∃ z : Word d, (z = 0 ∨ E z = unit i) ∧
      reported E (q.translated z) = reported E (q'.translated z) ∧
      (∀ c : Cost, F c (p.translated z) (q.translated z) = F c p q ∧
        F c (p.translated z) (q'.translated z) = F c p q') ∧
      tv (q.translated z) (q'.translated z) = tv q q' ∧
      Shift ((q.translated z).map E.toEquiv) ((q'.translated z).map E.toEquiv)
        (parityLaw d 0) (parityLaw d 1) (tv q q') := by
  let u := q.map E.toEquiv
  let v := q'.map E.toEquiv
  have hh : table u = table v := h
  have hs := table_shift hd hh
  have e : tv q q' = |(θ v).val - (θ u).val| := by
    rw [← table_tv hd hh]
    unfold u v tv
    simp only [Law.map_equiv]
    exact congrArg (fun r : ℝ => r/2)
      (Equiv.sum_comp E.toEquiv.symm (fun x => |q' x - q x|)).symm
  have he (z) := And.intro (reported_translated h z)
    (And.intro (fun c => And.intro (F_translated c p q z) (F_translated c p q' z))
      (tv_translated q q' z))
  rcases le_total 0 ((θ v).val - (θ u).val) with hn|hn
  · refine ⟨0,Or.inl rfl,(he _).1,(he _).2.1,(he _).2.2,?_⟩
    have hz (w : Law (Word d)) : w.translated 0 = w := by
      ext x
      rw [Law.translated_apply,add_zero]
    rw [hz,hz,e,abs_of_nonneg hn]
    exact hs
  · let z := E.symm (unit i)
    have hz : E z = unit i := E.apply_symm_apply _
    refine ⟨z,Or.inr hz,(he z).1,(he z).2.1,(he z).2.2,?_⟩
    rw [e,abs_of_nonpos hn]
    exact translated_sign (E := E) hd z (by rw [hz,parity_unit]) hs

end FirstBatch.III
