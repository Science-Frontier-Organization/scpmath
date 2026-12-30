import FirstBatch.IV.FiniteProduct

/-! # Exact gluing of finite couplings along a common marginal -/

open Finset
open scoped Classical

namespace FirstBatch.IV.FiniteLaw
noncomputable section

variable {Ω Γ ι : Type*} {P : FiniteLaw Ω} {Q : FiniteLaw Γ}
  {X : Ω → ι} {Y : Γ → ι}

def SameLaw (P : FiniteLaw Ω) (X : Ω → ι) (Q : FiniteLaw Γ) (Y : Γ → ι) :=
  ∀ f : ι → ℝ, P.avg (fun ω => f (X ω)) = Q.avg (fun γ => f (Y γ))

lemma SameLaw.symm (h : SameLaw P X Q Y) : SameLaw Q Y P X := fun f => (h f).symm

lemma SameLaw.branch_eq (h : SameLaw P X Q Y) (x : ι) : P.branch X x = Q.branch Y x :=
  h (fun i => if i = x then 1 else 0)

private def weight (P : FiniteLaw Ω) (X : Ω → ι) (Q : FiniteLaw Γ) (ω : Ω) (γ : Γ) :=
  P.mass ω * Q.mass γ / P.branch X (X ω)

private lemma sum_weight (h : SameLaw P X Q Y) {ω : Ω} (hω : ω ∈ P.atoms) :
    ∑ γ ∈ Q.atoms, (if X ω = Y γ then weight P X Q ω γ else 0) = P.mass ω := by
  by_cases hp : P.mass ω = 0
  · simp [weight,hp]
  have he : 0 < P.branch X (X ω) :=
    P.branch_pos (X := X) hω (lt_of_le_of_ne (P.nonneg _ hω) (Ne.symm hp))
  calc
    _ = P.mass ω * Q.branch Y (X ω) / P.branch X (X ω) := by
      rw [div_eq_mul_inv,show Q.branch Y (X ω) =
        Q.avg (fun γ => if Y γ = X ω then 1 else 0) from rfl,avg,mul_sum,sum_mul]
      apply sum_congr rfl
      intro γ _
      by_cases hh : X ω = Y γ
      · simp [weight,hh,div_eq_mul_inv]
      · simp [hh,Ne.symm hh]
    _ = _ := by rw [← h.branch_eq,mul_div_cancel_right₀ _ he.ne']

private lemma sum_weight_fst (h : SameLaw P X Q Y) (f : Ω → ℝ) :
    ∑ z ∈ (P.atoms ×ˢ Q.atoms).filter (fun z => X z.1 = Y z.2),
      weight P X Q z.1 z.2 * f z.1 = P.avg f := by
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun ω hω => ?_
  rw [← sum_weight h hω,sum_mul]
  exact sum_congr rfl fun γ _ => by simp [ite_mul]

private lemma sum_weight_snd (h : SameLaw P X Q Y) (f : Γ → ℝ) :
    ∑ z ∈ (P.atoms ×ˢ Q.atoms).filter (fun z => X z.1 = Y z.2),
      weight P X Q z.1 z.2 * f z.2 = Q.avg f := by
  rw [← sum_weight_fst h.symm f,sum_filter,sum_product,sum_filter,sum_product,sum_comm]
  refine sum_congr rfl fun γ _ => sum_congr rfl fun ω _ => ?_
  by_cases he : X ω = Y γ
  · simp [weight,he,h.branch_eq,mul_comm]
  · simp [he,Ne.symm he]

/-- There is a joint finite law, concentrated on equality of the common
coordinate. The two complete original marginals are retained. -/
theorem glue (h : SameLaw P X Q Y) :
    ∃ R : FiniteLaw (Ω × Γ),
      (∀ z ∈ R.atoms, z.1 ∈ P.atoms ∧ z.2 ∈ Q.atoms ∧ X z.1 = Y z.2) ∧
      (∀ f, R.avg (fun z => f z.1) = P.avg f) ∧ (∀ g, R.avg (fun z => g z.2) = Q.avg g) := by
  let R : FiniteLaw (Ω × Γ) :=
    { atoms := (P.atoms ×ˢ Q.atoms).filter (fun z => X z.1 = Y z.2)
      mass := fun z => weight P X Q z.1 z.2
      nonneg := by
        intro z hz
        obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hz).1
        exact div_nonneg (mul_nonneg (P.nonneg _ h₁) (Q.nonneg _ h₂))
          (P.branch_nonneg _ _)
      total := by simpa using sum_weight_fst h (fun _ => 1) }
  refine ⟨R,?_,sum_weight_fst h,sum_weight_snd h⟩
  intro z hz
  obtain ⟨hz,hx⟩ := mem_filter.mp hz
  exact ⟨(mem_product.mp hz).1,(mem_product.mp hz).2,hx⟩

end
end FirstBatch.IV.FiniteLaw
