import FirstBatch.III.Completion

/-! # An explicitly indexed linear program for the adjacent count

There are d disagreement means and d−1 change means. Every interval
constraint contributes four affine half spaces. -/

noncomputable section
open Finset
namespace FirstBatch.III.Adjacent.Program

variable {n : ℕ}

abbrev Var (n : ℕ) := Fin (n+1) ⊕ Fin n
abbrev Unknown (n : ℕ) := Var n → ℝ
abbrev Row (n : ℕ) := (Fin (n+1) ⊕ Fin n ⊕ Fin n) × Fin 4

theorem size (n : ℕ) :
    Fintype.card (Var n) = 2*n+1 ∧ Fintype.card (Row n) = 12*n+4 := by
  simp only [Var,Row,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
  omega

def phiVar (x : Unknown n) : Profile n := fun i => x (.inl i)
def omegaVar (x : Unknown n) : Changes n := fun j => x (.inr j)

def cost (n : ℕ) : Unknown n →ₗ[ℝ] ℝ where
  toFun x := objective (phiVar x) (omegaVar x)
  map_add' x y := by
    unfold objective
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [phiVar,omegaVar,Pi.add_apply]
    ring
  map_smul' a x := by
    simp only [objective,RingHom.id_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [phiVar,omegaVar,Pi.smul_apply,smul_eq_mul]
    ring

def residual (s t u : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then u - (s-t) else if k = 1 then u - (t-s) else
  if k = 2 then s+t-u else 2-s-t-u

theorem residual_nonneg (s t u : ℝ) :
    (∀ k, 0 ≤ residual s t u k) ↔ u ∈ interval s t := by
  rw [interval_iff]
  constructor
  · intro h
    exact ⟨sub_nonneg.mp (h 0),sub_nonneg.mp (h 1),sub_nonneg.mp (h 2),sub_nonneg.mp (h 3)⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩ k
    unfold residual
    split_ifs <;> exact sub_nonneg.mpr (by assumption)

def slack (H : Tables n) (x : Unknown n) (i : Row n) : ℝ :=
  match i.1 with
  | .inl j => residual (H.p₀ j) (H.p₁ j) (phiVar x j) i.2
  | .inr (.inl j) => residual (H.a₀ j) (H.a₁ j) (omegaVar x j) i.2
  | .inr (.inr j) => residual (phiVar x j.castSucc) (phiVar x j.succ) (omegaVar x j) i.2

def linear (H : Tables n) (i : Row n) : Unknown n →ₗ[ℝ] ℝ where
  toFun x := slack H x i - slack H 0 i
  map_add' x y := by
    rcases i with ⟨(j|j|j),k⟩ <;>
      simp only [slack,residual,omegaVar,phiVar,Pi.add_apply,Pi.zero_apply] <;>
      split_ifs <;> ring
  map_smul' a x := by
    rcases i with ⟨(j|j|j),k⟩ <;>
      simp only [slack,residual,omegaVar,phiVar,Pi.smul_apply,Pi.zero_apply,
        RingHom.id_apply,smul_eq_mul] <;> split_ifs <;> ring

def feasible (H : Tables n) (x : Unknown n) : Prop :=
  ∀ i : Row n, -slack H 0 i ≤ linear H i x

theorem feasible_iff (H : Tables n) (x : Unknown n) :
    feasible H x ↔ admissible H (phiVar x) (omegaVar x) := by
  have hs (i : Row n) : -slack H 0 i ≤ linear H i x ↔ 0 ≤ slack H x i := by
    change -slack H 0 i ≤ slack H x i - slack H 0 i ↔ _
    constructor <;> intro <;> linarith
  simp only [feasible,hs]
  constructor
  · intro h
    exact ⟨fun j => (residual_nonneg ..).mp (fun k => h (.inl j,k)),fun j =>
      ⟨(residual_nonneg ..).mp (fun k => h (.inr (.inl j),k)),
       (residual_nonneg ..).mp (fun k => h (.inr (.inr j),k))⟩⟩
  · rintro ⟨h₀,h₁⟩ ⟨(j|j|j),k⟩
    · exact (residual_nonneg ..).mpr (h₀ j) k
    · exact (residual_nonneg ..).mpr (h₁ j).1 k
    · exact (residual_nonneg ..).mpr (h₁ j).2 k

theorem optimum {H : Tables n} (hc : Consistent H) :
    ∃ v, IsLeast {v : ℝ | ∃ x, feasible H x ∧ cost n x = v} v ∧
      IsLeast {v : ℝ | ∃ p q, observe p q = H ∧ ρ p q = v} v := by
  obtain ⟨v,h,hv⟩ := least_linear_program hc
  refine ⟨v,⟨?_,?_⟩,hv⟩
  · obtain ⟨φ,ω,ha,he⟩ := h.1
    exact ⟨Sum.elim φ ω,(feasible_iff ..).mpr ha,he⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact h.2 ⟨_,_,(feasible_iff ..).mp hx,rfl⟩

end FirstBatch.III.Adjacent.Program
