import FirstBatch.III.Encoding
import Mathlib.LinearAlgebra.Basis.Defs

/-! # Section 5.1. Prefixes as an actual basis over the binary field

Coordinate i of the basis is P_{i+1}. Omitting the zeroth difference
drops the coefficient of P₀ = 0. This works also in dimension zero. -/

noncomputable section
namespace FirstBatch.III
variable {d : ℕ}

/-- The inverse takes a coefficient vector, extends it to even parity,
then uses the same prefix sum as the path inversion. -/
def prefixCoordinates (d : ℕ) : Encoding d where
  toFun x := rest (D 0 x)
  invFun t := assemble (extend 0 t)
  left_inv x := by
    change assemble (extend 0 (rest (D 0 x))) = x
    rw [extend_rest _ (parity_D 0 x),assemble_D]
  right_inv t := by
    change rest (D 0 (assemble (extend 0 t))) = t
    have h := D_assemble (extend 0 t)
    rw [parity_extend] at h
    rw [h,rest_extend]
  map_add' x y := by
    have h := D_add 0 0 x y
    rw [zero_add] at h
    rw [← h]
    rfl
  map_smul' b x := by
    rcases bit_cases b with rfl | rfl
    · funext i
      simp [rest_apply]
    · simp

theorem prefixCoordinates_value (x : Word d) (z : Bit) (i : Fin d) :
    prefixCoordinates d x i = D z x i.succ := by
  change D 0 x i.succ = _
  rw [D_assignment,D_assignment]
  simp [unit]

/-- P₁,…,P_d in precisely the paper's order. -/
def prefixBasis (d : ℕ) : Basis (Fin d) Bit (Word d) :=
  Basis.ofEquivFun (prefixCoordinates d)

@[simp] theorem prefixBasis_apply (i : Fin d) : prefixBasis d i = pref i.succ := by
  rw [prefixBasis,Basis.coe_ofEquivFun]
  apply (prefixCoordinates d).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  rw [prefixCoordinates_value _ 0,D_assignment,difference_pref]
  simp [Pi.single_apply,unit]

theorem prefixBasis_repr (x : Word d) (z : Bit) (i : Fin d) :
    (prefixBasis d).repr x i = D z x i.succ := by
  rw [prefixBasis,Basis.ofEquivFun_repr_apply,prefixCoordinates_value _ z]

theorem prefixes_form_basis (d : ℕ) :
    LinearIndependent Bit (fun i : Fin d => pref i.succ) ∧
    Submodule.span Bit (Set.range (fun i : Fin d => pref i.succ)) = ⊤ := by
  simp only [← prefixBasis_apply]
  exact ⟨(prefixBasis d).linearIndependent,(prefixBasis d).span_eq⟩

/-- The nonzero reported parity functional cannot vanish on a basis.
The extra coordinate P₀ guarantees a zero in the other block. -/
theorem prefix_parity_blocks (E : Encoding d) (hd : 0 < d) :
    mask E 0 = 0 ∧ ∃ i : Fin d, mask E i.succ = 1 := by
  refine ⟨mask_zero E,?_⟩
  by_contra h
  let f : Word d →ₗ[Bit] Bit := (parityLinear d).comp E.toLinearMap
  have z : f = 0 := by
    apply (prefixBasis d).ext
    intro i
    rw [prefixBasis_apply]
    change mask E i.succ = 0
    exact (bit_cases _).resolve_right (fun u => h ⟨i,u⟩)
  have q := LinearMap.congr_fun z (E.symm (unit ⟨0,hd⟩))
  change parity (E (E.symm _)) = 0 at q
  simp at q

#print axioms prefixes_form_basis
#print axioms prefix_parity_blocks
end FirstBatch.III
