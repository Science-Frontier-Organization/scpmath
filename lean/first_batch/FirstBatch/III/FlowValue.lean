import FirstBatch.III.Flow

/-! # A largest pure subcoupling and its completion -/

noncomputable section
open Finset
namespace FirstBatch.III.Network

variable {d : ℕ} {p q : Law (Word d)} {w : Law (Word d × Word d)}

/-- Remove the impure middle arcs from any coupling. -/
def route (hw : Coupling p q w) : Flow p q where
  edge x y := if r x y = 0 then w (x,y) else 0
  nonneg x y := by split <;> [exact w.nonneg _; exact le_rfl]
  pure x y h := if_neg h
  sink x := by
    rw [←((coupling_iff w).mp hw).1 x]
    exact sum_le_sum fun y _ => by split <;> [exact le_rfl; exact w.nonneg _]
  source y := by
    rw [←((coupling_iff w).mp hw).2 y]
    exact sum_le_sum fun x _ => by split <;> [exact le_rfl; exact w.nonneg _]

/-- The transported pure mass plus the exceptional mass equals one. -/
theorem route_value (hw : Coupling p q w) :
    (route hw).value = 1 - w.mean Cost.exception.fare := by
  rw [eq_sub_iff_add_eq,Flow.value,Law.mean,Fintype.sum_prod_type,←sum_add_distrib]
  have e : ∑ x, ∑ y, w (x,y) = 1 := by rw [←Fintype.sum_prod_type]; exact w.total
  refine Eq.trans (sum_congr rfl fun x _ => ?_) e
  rw [Flow.row,←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [route,Cost.fare,Cost.exception_apply]
  split <;> simp

namespace Flow

variable (f : Flow p q)

/-- Pure middle arcs remain present after any pairing of the residual masses. -/
theorem route_dominates (z : f.Residual) (x y) :
    f.edge x y ≤ (route (complete_coupling z)).edge x y := by
  change f.edge x y ≤ if r x y = 0 then f.edge x y + z.amount x y else 0
  split_ifs with h
  · exact le_add_of_nonneg_right (z.nonneg x y)
  · exact (f.pure x y h).le

theorem complete_bound (z : f.Residual) :
    (complete z).mean Cost.exception.fare ≤ 1 - f.value := by
  have e : f.value ≤ (route (complete_coupling z)).value :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => f.route_dominates z x y
  rw [route_value] at e
  linarith

lemma upper : f.value ≤ 1 - η p q := by
  have e : η p q ≤ 1 - f.value :=
    (transport_le Cost.exception.fare (complete_coupling f.independent)).trans
      (f.complete_bound f.independent)
  linarith

end Flow

theorem max_value (p q : Law (Word d)) :
    IsGreatest (Set.range (@Flow.value d p q)) (1 - η p q) := by
  obtain ⟨w,hw,e,_⟩ := optimal Cost.exception.fare p q
  refine ⟨⟨route hw,?_⟩,?_⟩
  · rw [route_value,e]; rfl
  · rintro _ ⟨f,rfl⟩
    exact f.upper

theorem maximum_exists (p q : Law (Word d)) : ∃ f : Flow p q, f.Maximum := by
  obtain ⟨f,h⟩ := (max_value p q).1
  exact ⟨f,fun g => g.upper.trans_eq h.symm⟩

theorem Flow.maximum_iff (f : Flow p q) : f.Maximum ↔ f.value = 1 - η p q := by
  obtain ⟨g,h⟩ := (max_value p q).1
  exact ⟨fun a => le_antisymm f.upper (h.symm.trans_le (a g)),fun e k => k.upper.trans_eq e.symm⟩

/-- Every possible residual pairing completes a maximum flow optimally. -/
theorem Flow.complete_optimal {f : Flow p q} (h : f.Maximum) (z : f.Residual) :
    Coupling p q (Flow.complete z) ∧ (Flow.complete z).mean Cost.exception.fare = η p q := by
  have e := f.maximum_iff.mp h
  refine ⟨Flow.complete_coupling z,le_antisymm ?_
    (transport_le Cost.exception.fare (Flow.complete_coupling z))⟩
  exact (f.complete_bound z).trans_eq (by rw [e]; ring)

end FirstBatch.III.Network
