import FirstBatch.IV.Pixel

open MeasureTheory Finset
open scoped Classical ENNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid

/-! Passing from measurable finite-valued observations to the finite
avoidance identity without an independence assumption. -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section
variable (P) (B : Config) {X : Ω → Config} (m : Measurable X)
    (h : ∀ ω, X ω ⊆ B)
include m h

lemma partition_config (E : Config → Prop) :
    P.real {ω | E (X ω)} =
      ∑ S ∈ B.powerset, P.real {ω | X ω = S} * (if E S then 1 else 0) := by
  let L := B.powerset.filter E
  have q : {ω | E (X ω)} = ⋃ S ∈ L, {ω | X ω = S} := by
    ext ω
    rw [Set.mem_iUnion₂]
    constructor
    · intro e
      exact ⟨X ω,mem_filter.mpr ⟨mem_powerset.mpr (h _),e⟩,rfl⟩
    · rintro ⟨S,hS,hs⟩
      change X ω = S at hs
      change E (X ω)
      rw [hs]
      exact (mem_filter.mp hS).2
  have d : (L : Set Config).PairwiseDisjoint (fun S => {ω | X ω = S}) := by
    intro i _ j _ g
    exact Set.disjoint_left.mpr fun ω a b =>
      g ((show X ω = i from a).symm.trans b)
  rw [q,measureReal_biUnion_finset d (fun S _ => m (measurableSet_singleton S))]
  simp only [L,sum_filter,mul_ite,mul_one,mul_zero]

def configLaw : FiniteLaw Config where
  atoms := B.powerset
  mass S := P.real {ω | X ω = S}
  nonneg _ _ := measureReal_nonneg
  total := by
    simpa using (partition_config P B m h (fun _ => True)).symm

lemma config_probability (E : Config → Prop) :
    (configLaw P B m h).prob E = P.real {ω | E (X ω)} :=
  (partition_config P B m h E).symm

theorem bits_of_void (p : Chances Edge)
    (v : ∀ T ⊆ B, P.real {ω | X ω ∩ T = ∅} =
      (bits p B).avg (fun S => emptyBox T S)) :
    P.map X = (bits p B).toMeasure := by
  let L := configLaw P B m h
  have g : ∀ T ⊆ B, L.avg (fun S => emptyBox T S) =
      (bits p B).avg (fun S => emptyBox T S) := by
    intro T hT
    rw [←v T hT,←config_probability P B m h (fun S => S ∩ T = ∅)]
    apply L.avg_congr
    intro S _
    by_cases a : S ∩ T = ∅ <;> simp [emptyBox,a]
  have eq := law_of_avoidance (P:=L) (Q:=bits p B) (A:=B) (X:=id) (Y:=id)
    (fun _ hS => mem_powerset.mp hS) (fun _ hS => (bits_atoms p).mp hS) g
  ext s hs
  rw [Measure.map_apply m hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change P.real {ω | X ω ∈ s} = (bits p B).toMeasure.real s
  rw [←config_probability P B m h (fun S => S ∈ s),FiniteLaw.toMeasure_real]
  exact eq (fun S => if S ∈ s then 1 else 0)
end

end
end FirstBatch.IV.Poisson
