import FirstBatch.II.Power
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Image

/-! # Optimization over ordered partitions (beginning of §4). -/

namespace FirstBatch.II

namespace Blocks
variable {I J : Type}

theorem sum_map (t : Blocks I) (g : I → J) (f : J → ℕ) :
    (t.map g).sum f = t.sum (fun i => f (g i)) := by
  induction t with
  | last i => rfl
  | cons i t ih => simp [map,sum,ih]

theorem least_map (t : Blocks I) (g : I → J) (f : J → ℕ) :
    (t.map g).least f = t.least (fun i => f (g i)) := by
  induction t with
  | last i => rfl
  | cons i t ih => simp [map,least,ih]

theorem least_le_sum (t : Blocks I) (f : I → ℕ) : t.least f ≤ t.sum f := by
  cases t with
  | last i => exact le_refl _
  | cons i t => simp only [least,sum]; omega

end Blocks

abbrev Length := { n : ℕ // 0 < n }
abbrev Ordered := Blocks Length

def partitions (n : ℕ) : Set Ordered := { w | w.sum Subtype.val = n }

namespace Pattern
variable (A : Pattern)

def blockLength (i : A.I) : Length := ⟨A.width i,(A.F i).pos⟩

noncomputable def best (l : Length) : A.I := Classical.choose (A.maximum l.2).2

theorem best_width (l : Length) : A.width (A.best l) = l.val :=
  (Classical.choose_spec (A.maximum l.2).2).1

theorem best_value (l : Length) : A.value (A.best l) = A.k l.val :=
  (Classical.choose_spec (A.maximum l.2).2).2

noncomputable def scoreL (w : Ordered) :=
  min (w.sum (fun _ => 1)) (w.least (fun l => A.k l.val))

noncomputable def scoreR (w : Ordered) :=
  min (w.sum (fun l => A.k l.val)) (w.least Subtype.val)

theorem realize_width (w : Ordered) : (w.map A.best).sum A.width = w.sum Subtype.val := by
  rw [Blocks.sum_map]
  simp only [A.best_width]

theorem scoreL_le {n : ℕ} {w : Ordered} (h : w ∈ partitions n) : A.scoreL w ≤ A.L.k n := by
  have e := A.L.value_le (w.map A.best)
  rw [A.L_len,A.realize_width,show w.sum Subtype.val = n from h,A.L_value,
    Blocks.sum_map,Blocks.least_map] at e
  simpa only [A.best_value] using e

theorem scoreR_le {n : ℕ} {w : Ordered} (h : w ∈ partitions n) : A.scoreR w ≤ A.R.k n := by
  have e := A.R.value_le (w.map A.best)
  rw [A.R_len,A.realize_width,show w.sum Subtype.val = n from h,A.R_value,
    Blocks.sum_map,Blocks.least_map] at e
  simpa only [A.best_value,A.best_width] using e

theorem ordered_L {n : ℕ} (hn : 0 < n) :
    IsGreatest (A.scoreL '' partitions n) (A.L.k n) := by
  constructor
  · obtain ⟨t,ht,hv⟩ := (A.L.maximum hn).2
    let w := Blocks.map A.blockLength t
    have hw : w ∈ partitions n := by
      change (Blocks.map A.blockLength t).sum Subtype.val = n
      rw [Blocks.sum_map]
      exact (A.L_len t).symm.trans ht
    refine ⟨w,hw,le_antisymm (A.scoreL_le hw) ?_⟩
    change A.L.value t = _ at hv
    rw [← hv,A.L_value,scoreL,Blocks.sum_map,Blocks.least_map]
    exact min_le_min le_rfl (Blocks.least_mono A.value_le t)
  · rintro _ ⟨w,h,rfl⟩
    exact A.scoreL_le h

theorem ordered_R {n : ℕ} (hn : 0 < n) :
    IsGreatest (A.scoreR '' partitions n) (A.R.k n) := by
  constructor
  · obtain ⟨t,ht,hv⟩ := (A.R.maximum hn).2
    let w := Blocks.map A.blockLength t
    have hw : w ∈ partitions n := by
      change (Blocks.map A.blockLength t).sum Subtype.val = n
      rw [Blocks.sum_map]
      exact (A.R_len t).symm.trans ht
    refine ⟨w,hw,le_antisymm (A.scoreR_le hw) ?_⟩
    change A.R.value t = _ at hv
    rw [← hv,A.R_value,scoreR,Blocks.sum_map,Blocks.least_map]
    exact min_le_min (Blocks.sum_mono A.value_le t) le_rfl
  · rintro _ ⟨w,h,rfl⟩
    exact A.scoreR_le h

end Pattern
end FirstBatch.II
