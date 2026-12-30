import FirstBatch.V.IID

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

/-- Deterministic disjoint group labels. Observing group i, trial j
requires just trial pair(i,j) of the original fresh-case stream. -/
def grid (w : ℕ → α) (i j : ℕ) := w (Nat.pair i j)
def flatten (v : ℕ → ℕ → α) (k : ℕ) := v (Nat.unpair k).1 (Nat.unpair k).2

@[fun_prop] theorem meas_grid : Measurable (grid (α:=α)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _

@[fun_prop] theorem meas_flatten : Measurable (flatten (α:=α)) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

def gridEquiv : (ℕ → α) ≃ᵐ (ℕ → ℕ → α) where
  toFun := grid
  invFun := flatten
  left_inv w := by funext k; simp [flatten,grid]
  right_inv v := by funext i j; simp [flatten,grid]
  measurable_toFun := meas_grid
  measurable_invFun := meas_flatten

theorem flatten_law (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving flatten (iid (iid μ)) (iid μ) := by
  refine ⟨meas_flatten,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  let A := s.image fun k => (Nat.unpair k).1
  let B := s.image fun k => (Nat.unpair k).2
  let E := (A ×ˢ B).image Nat.pairEquiv
  let T (k : ℕ) := if k ∈ s then t k else Set.univ
  have mt (k : ℕ) : MeasurableSet (T k) := by
    unfold T; split_ifs with h
    · exact ht _ h
    · exact MeasurableSet.univ
  let U (i : ℕ) := Set.pi (↑B) fun j => T (Nat.pair i j)
  have mu (i : ℕ) : MeasurableSet (U i) :=
    MeasurableSet.pi B.countable_toSet (fun _ _ => mt _)
  have sub : s ⊆ E := by
    intro k hk
    exact mem_image.mpr ⟨Nat.unpair k,mem_product.mpr
      ⟨mem_image_of_mem _ hk,mem_image_of_mem _ hk⟩,Nat.pair_unpair _⟩
  have e : flatten ⁻¹' Set.pi (↑s) t = Set.pi (↑A) U := by
    ext w
    constructor
    · intro h i _ j _
      change w i j ∈ T (Nat.pair i j)
      by_cases q : Nat.pair i j ∈ s
      · simpa [flatten,T,q] using h (Nat.pair i j) q
      · simp [T,q]
    · intro h k hk
      have hs : k ∈ s := hk
      have g := h (Nat.unpair k).1 (mem_image_of_mem _ hs)
        (Nat.unpair k).2 (mem_image_of_mem _ hs)
      change w (Nat.unpair k).1 (Nat.unpair k).2 ∈ T (Nat.pair (Nat.unpair k).1 (Nat.unpair k).2) at g
      simpa [flatten,Nat.pair_unpair,T,hs] using g
  rw [Measure.map_apply meas_flatten (MeasurableSet.pi s.countable_toSet ht), e,
    iid,Measure.infinitePi_pi _ (fun i _ => mu i)]
  have nu (i) : iid μ (U i) = ∏ j ∈ B, μ (T (Nat.pair i j)) :=
    Measure.infinitePi_pi _ (fun _ _ => mt _)
  have rb : (∏ k ∈ E, μ (T k)) = ∏ k ∈ s, μ (t k) := by
    apply prod_congr_of_eq_on_inter
    · intro k _ h; simp [T,h]
    · exact fun k hk h => False.elim (h (sub hk))
    · intro k _ h; simp [T,h]
  rw [←rb]
  unfold E
  rw [prod_image Nat.pairEquiv.injective.injOn,prod_product]
  exact prod_congr rfl fun i _ => nu i

theorem grid_law (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving grid (iid μ) (iid (iid μ)) :=
  MeasurePreserving.symm (gridEquiv (α:=α)).symm (flatten_law μ)

end
end FirstBatch.V
