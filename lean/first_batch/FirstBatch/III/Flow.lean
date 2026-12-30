import FirstBatch.III.Matching

/-! # The layered flow network of §3.1

The treatment vertices y receive capacity q(y) from the source. The control
vertices x have capacity p(x) to the sink. A middle arc y → x exists exactly
for a pure pair and has capacity two. Flow conservation fixes the two outer
layers from the nonnegative matrix of flows on the middle arcs.
-/

noncomputable section
open Finset
namespace FirstBatch.III.Network

variable {d : ℕ} {p q : Law (Word d)}

structure Flow (p q : Law (Word d)) where
  edge : Word d → Word d → ℝ
  nonneg : ∀ x y, 0 ≤ edge x y
  pure : ∀ x y, r x y ≠ 0 → edge x y = 0
  sink : ∀ x, ∑ y, edge x y ≤ p x
  source : ∀ y, ∑ x, edge x y ≤ q y

namespace Flow

def row (f : Flow p q) (x : Word d) := ∑ y, f.edge x y
def col (f : Flow p q) (y : Word d) := ∑ x, f.edge x y
def value (f : Flow p q) := ∑ x, f.row x
def left (f : Flow p q) (x : Word d) := p x - f.row x
def right (f : Flow p q) (y : Word d) := q y - f.col y
def Maximum (f : Flow p q) := ∀ g : Flow p q, g.value ≤ f.value

variable (f : Flow p q)

lemma row_nonneg (x) : 0 ≤ f.row x := sum_nonneg fun y _ => f.nonneg x y
lemma col_nonneg (y) : 0 ≤ f.col y := sum_nonneg fun x _ => f.nonneg x y
lemma left_nonneg (x) : 0 ≤ f.left x := sub_nonneg.mpr (f.sink x)
lemma right_nonneg (y) : 0 ≤ f.right y := sub_nonneg.mpr (f.source y)

/-- The stated capacity two is redundant since each arc carries at most one. -/
theorem middle (x y) : f.edge x y ≤ if r x y = 0 then 2 else 0 := by
  split_ifs with h
  · have e : f.edge x y ≤ f.row x :=
      single_le_sum (f := fun j => f.edge x j) (fun j _ => f.nonneg x j) (mem_univ y)
    exact e.trans ((f.sink x).trans ((p.le_one x).trans (by norm_num)))
  · exact (f.pure x y h).le

lemma sum_col : ∑ y, f.col y = f.value := sum_comm
lemma value_le_one : f.value ≤ 1 :=
  (sum_le_sum (fun x _ => f.sink x)).trans_eq p.total

lemma sum_left : ∑ x, f.left x = 1 - f.value := by
  simp only [left,sum_sub_distrib,Law.total,value]

lemma sum_right : ∑ y, f.right y = 1 - f.value := by
  simp only [right,sum_sub_distrib,Law.total,sum_col]

lemma left_le (x) : f.left x ≤ 1 - f.value := by
  rw [←f.sum_left]
  exact single_le_sum (fun i _ => f.left_nonneg i) (mem_univ x)

lemma right_le (y) : f.right y ≤ 1 - f.value := by
  rw [←f.sum_right]
  exact single_le_sum (fun i _ => f.right_nonneg i) (mem_univ y)

/-- Unmatched masses can be paired by any nonnegative filling with these margins. -/
structure Residual (f : Flow p q) where
  amount : Word d → Word d → ℝ
  nonneg : ∀ x y, 0 ≤ amount x y
  sum_row : ∀ x, ∑ y, amount x y = f.left x
  sum_col : ∀ y, ∑ x, amount x y = f.right y

/-- One such filling. It is zero if the original flow is already complete. -/
def independent : f.Residual where
  amount x y := f.left x * f.right y / (1-f.value)
  nonneg x y := div_nonneg (mul_nonneg (f.left_nonneg x) (f.right_nonneg y))
    (sub_nonneg.mpr f.value_le_one)
  sum_row x := by
    simp only [div_eq_mul_inv,←sum_mul,←mul_sum,sum_right]
    rw [←div_eq_mul_inv]
    by_cases h : 1-f.value = 0
    · have e := le_antisymm ((f.left_le x).trans_eq h) (f.left_nonneg x)
      simp [e]
    · exact mul_div_cancel_right₀ _ h
  sum_col y := by
    simp only [div_eq_mul_inv,←sum_mul,sum_left]
    rw [←div_eq_mul_inv,mul_comm]
    by_cases h : 1-f.value = 0
    · have e := le_antisymm ((f.right_le y).trans_eq h) (f.right_nonneg y)
      simp [e]
    · exact mul_div_cancel_right₀ _ h

end Flow

/-- Marginal constraints expressed on the rows and columns of a joint law. -/
lemma coupling_iff (w : Law (Word d × Word d)) :
    Coupling p q w ↔ (∀ x, ∑ y, w (x,y) = p x) ∧ (∀ y, ∑ x, w (x,y) = q y) := by
  have first (x : Word d) : w.map Prod.fst x = ∑ y, w (x,y) := by
    rw [Law.map_apply,Fintype.sum_prod_type,sum_comm]
    simp
  have second (y : Word d) : w.map Prod.snd y = ∑ x, w (x,y) := by
    rw [Law.map_apply,Fintype.sum_prod_type]
    simp
  simp_rw [←first,←second]
  exact ⟨fun h => ⟨fun x => congrArg (fun z : Law _ => z x) h.1,
    fun y => congrArg (fun z : Law _ => z y) h.2⟩,fun h => ⟨Law.ext h.1,Law.ext h.2⟩⟩

namespace Flow

variable {f : Flow p q}

/-- Add an arbitrary residual pairing to the middle arcs. -/
def complete (z : f.Residual) : Law (Word d × Word d) :=
  Law.ofFun (fun a => f.edge a.1 a.2 + z.amount a.1 a.2)
    (fun _ => add_nonneg (f.nonneg ..) (z.nonneg ..)) (by
      rw [Fintype.sum_prod_type]
      refine Eq.trans (sum_congr rfl (g := fun x => p x) fun x _ => ?_) p.total
      rw [sum_add_distrib,z.sum_row,left,row,add_sub_cancel])

theorem complete_row (z : f.Residual) (x) : ∑ y, complete z (x,y) = p x := by
  change ∑ y, (f.edge x y + z.amount x y) = _
  rw [sum_add_distrib,z.sum_row,left,row,add_sub_cancel]

theorem complete_col (z : f.Residual) (y) : ∑ x, complete z (x,y) = q y := by
  change ∑ x, (f.edge x y + z.amount x y) = _
  rw [sum_add_distrib,z.sum_col,right,col,add_sub_cancel]

theorem complete_coupling (z : f.Residual) : Coupling p q (complete z) :=
  (coupling_iff _).mpr ⟨complete_row z,complete_col z⟩

end Flow

end FirstBatch.III.Network
