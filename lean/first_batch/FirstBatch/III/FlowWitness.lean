import FirstBatch.III.FlowChange
import FirstBatch.III.FlowCut
import FirstBatch.III.FlowValue

/-! # Maximum flow, minimum cut and equation (5)

A treatment vertex belongs to the source side when it can have free capacity
in some rerouting that keeps the control marginals and preserves every
positive middle arc. This description avoids an algorithmic termination
assumption for real-valued capacities.
-/

noncomputable section
open Finset
open scoped Classical
namespace FirstBatch.III.Network

variable {d : ℕ} {p q : Law (Word d)}

namespace Flow

variable (f : Flow p q)

def flexible : Vertices d := univ.filter fun y =>
  ∃ g : Flow p q, (∀ x, g.row x = f.row x) ∧
    (∀ x u, 0 < f.edge x u → 0 < g.edge x u) ∧ 0 < g.right y

theorem mem_flexible (y) :
    y ∈ f.flexible ↔ ∃ g : Flow p q, (∀ x, g.row x = f.row x) ∧
    (∀ x u, 0 < f.edge x u → 0 < g.edge x u) ∧ 0 < g.right y := by
  simp [flexible]

theorem saturated_outside {y} (h : y ∉ f.flexible) : f.col y = q y := by
  by_contra e
  have hy : 0 < f.right y := sub_pos.mpr ((show f.col y ≤ q y from f.source y).lt_of_ne e)
  exact h ((f.mem_flexible y).mpr ⟨f,fun _ => rfl,fun _ _ => id,hy⟩)

/-- Every positive arc entering the neighbor set comes from the source side. -/
theorem closed_under_reverse {x u} (hx : x ∈ pureNeighbors f.flexible)
    (hu : 0 < f.edge x u) : u ∈ f.flexible := by
  obtain ⟨y,hy,hxy⟩ := mem_pureNeighbors.mp hx
  obtain ⟨g,hg,hs,hf⟩ := (f.mem_flexible y).mp hy
  obtain ⟨k,hk,ht,hu'⟩ := transfer hxy hf (hs x u hu)
  exact (f.mem_flexible u).mpr ⟨k,fun i => (hk i).trans (hg i),
    fun i j he => ht i j (hs i j he),hu'⟩

theorem saturated_neighbors (hm : f.Maximum) {x} (hx : x ∈ pureNeighbors f.flexible) :
    f.row x = p x := by
  obtain ⟨y,hy,hxy⟩ := mem_pureNeighbors.mp hx
  obtain ⟨g,hg,_,hf⟩ := (f.mem_flexible y).mp hy
  have e : g.value = f.value := sum_congr rfl fun i _ => hg i
  have hgm : g.Maximum := fun k => (hm k).trans_eq e.symm
  exact (hg x).symm.trans (sub_eq_zero.mp (saturated hgm hxy hf)).symm

theorem source_side_sum (hm : f.Maximum) {x} (hx : x ∈ pureNeighbors f.flexible) :
    ∑ y ∈ f.flexible, f.edge x y = p x := by
  refine Eq.trans (sum_subset (subset_univ f.flexible) ?_) (f.saturated_neighbors hm hx)
  intro y _ hy
  exact le_antisymm (le_of_not_gt fun e => hy (f.closed_under_reverse hx e)) (f.nonneg x y)

/-- A cut of exactly the same value as the given maximum flow. -/
theorem witness (hm : f.Maximum) :
    f.value = capacity p q (f.flexible,pureNeighbors f.flexible) := by
  rw [split_value f f.flexible,neighbor_cut,←mass_compl,mass_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun y hy => f.saturated_outside (mem_compl.mp hy))
    (sum_congr rfl fun _ hx => f.source_side_sum hm hx)

end Flow

/-- Max-flow/min-cut specialized to the real capacities in §3.1. -/
theorem maxflow_mincut (p q : Law (Word d)) :
    IsGreatest (Set.range (@Flow.value d p q)) (1 - η p q) ∧
    IsLeast (Set.range (capacity p q)) (1 - η p q) := by
  obtain ⟨f,hf⟩ := maximum_exists p q
  have he := f.maximum_iff.mp hf
  refine ⟨max_value p q,⟨_,(f.witness hf).symm.trans he⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  exact he.symm.trans_le (f.weak s)

/-- The Hall-deficiency formula via flows, independently of dual rounding. -/
theorem matching (p q : Law (Word d)) :
    IsGreatest (Set.range (fun T => mass q T - mass p (pureNeighbors T))) (η p q) := by
  obtain ⟨f,hf⟩ := maximum_exists p q
  have he := f.maximum_iff.mp hf
  refine ⟨⟨f.flexible,?_⟩,?_⟩
  · have e := f.witness hf
    rw [neighbor_cut] at e
    change mass q f.flexible - mass p (pureNeighbors f.flexible) = η p q
    linarith
  · rintro _ ⟨T,rfl⟩
    have e := f.weak (T,pureNeighbors T)
    rw [neighbor_cut] at e
    change mass q T - mass p (pureNeighbors T) ≤ η p q
    linarith

end FirstBatch.III.Network
