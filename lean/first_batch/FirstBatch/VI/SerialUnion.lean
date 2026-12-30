import FirstBatch.VI.SweepPhysical

/-! The two constant-budget consequences of Theorem 4.2. -/
namespace FirstBatch.VI.Sweep
open Phase7B

theorem constant_budget (c : ℕ) :
    TapeMachine.Class (fun _ => c) = TapeMachine.Class (fun _ => 0) := by
  simpa using theorem42 (fun _ => 0) c

theorem constant_budget_union :
    (⋃ c : ℕ, {f | TapeMachine.Class (fun _ => c) f}) =
      {f | TapeMachine.Class (fun _ => 0) f} := by
  ext f
  rw [Set.mem_iUnion]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨c,h⟩
    rwa [constant_budget c] at h
  · exact fun h => ⟨0,h⟩

#print axioms constant_budget_union
end FirstBatch.VI.Sweep
