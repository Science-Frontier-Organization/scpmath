import FirstBatch.IV.FiniteLaw
import Mathlib.Data.Finset.Prod

/-! # Finite pushforwards, products and independent arrays

Slot couplings need a different probability law in each row. This
construction permits arbitrary ambient types with finite supports.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.FiniteLaw
noncomputable section

variable {Ω Γ ι : Type*} (P : FiniteLaw Ω) (Q : FiniteLaw Γ)

def point (ω : Ω) : FiniteLaw Ω where
  atoms := {ω}
  mass _ := 1
  nonneg _ _ := zero_le_one
  total := by simp

@[simp] lemma avg_point (ω : Ω) (f : Ω → ℝ) : (point ω).avg f = f ω := by
  simp [point,avg]

def pair : FiniteLaw (Ω × Γ) where
  atoms := P.atoms ×ˢ Q.atoms
  mass z := P.mass z.1 * Q.mass z.2
  nonneg z hz := mul_nonneg (P.nonneg _ (mem_product.mp hz).1)
    (Q.nonneg _ (mem_product.mp hz).2)
  total := by simp only [sum_product,← mul_sum,Q.total,mul_one,P.total]

@[simp] lemma mem_pair {z : Ω × Γ} :
    z ∈ (P.pair Q).atoms ↔ z.1 ∈ P.atoms ∧ z.2 ∈ Q.atoms := mem_product

lemma avg_pair (f : Ω × Γ → ℝ) :
    (P.pair Q).avg f = P.avg (fun ω => Q.avg (fun γ => f (ω,γ))) := by
  simp only [avg,pair,sum_product,mul_sum,mul_assoc]

lemma avg_pair_mul (f : Ω → ℝ) (g : Γ → ℝ) :
    (P.pair Q).avg (fun z => f z.1 * g z.2) = P.avg f * Q.avg g := by
  rw [avg_pair]
  simp only [avg_const_mul,avg_mul_const]

lemma avg_pair_fst (f : Ω → ℝ) :
    (P.pair Q).avg (fun z => f z.1) = P.avg f := by simp [avg_pair]

lemma avg_pair_snd (g : Γ → ℝ) :
    (P.pair Q).avg (fun z => g z.2) = Q.avg g := by simp [avg_pair]

def branch (X : Ω → Γ) (x : Γ) := P.avg (fun ω => if X ω = x then 1 else 0)

lemma branch_nonneg (X : Ω → Γ) (x : Γ) : 0 ≤ P.branch X x :=
  P.avg_nonneg fun _ _ => by split <;> norm_num

lemma branch_sum (X : Ω → Γ) {T : Finset Γ}
    (hx : ∀ ω ∈ P.atoms, X ω ∈ T) (f : Γ → ℝ) :
    ∑ x ∈ T, P.branch X x * f x = P.avg (fun ω => f (X ω)) := by
  unfold branch
  simp only [← avg_mul_const]
  rw [← avg_sum P T (fun x ω => (if X ω = x then 1 else 0) * f x)]
  exact P.avg_congr fun ω hω => by simp [ite_mul,hx ω hω]

lemma branch_pos {X : Ω → Γ} {ω : Ω} (hω : ω ∈ P.atoms) (hp : 0 < P.mass ω) :
    0 < P.branch X (X ω) := by
  unfold branch avg
  apply sum_pos' _ ⟨ω,hω,by simpa using hp⟩
  intro γ hγ
  exact mul_nonneg (P.nonneg _ hγ) (by dsimp; split <;> norm_num)

def push [DecidableEq Γ] (X : Ω → Γ) : FiniteLaw Γ where
  atoms := P.atoms.image X
  mass := P.branch X
  nonneg _ _ := P.branch_nonneg _ _
  total := by
    simpa using P.branch_sum X (T := P.atoms.image X)
      (fun _ h => mem_image_of_mem X h) (fun _ => 1)

@[simp] lemma avg_push [DecidableEq Γ] (X : Ω → Γ) (f : Γ → ℝ) :
    (P.push X).avg f = P.avg (fun ω => f (X ω)) :=
  P.branch_sum X (fun _ h => mem_image_of_mem X h) f

variable {J : Finset ι} {D : ι → FiniteLaw Ω}

/-- A product over a finite set of coordinates. -/
structure Independent (D : ι → FiniteLaw Ω) (J : Finset ι) (R : FiniteLaw (ι → Ω)) : Prop where
  support : ∀ x ∈ R.atoms, ∀ i ∈ J, x i ∈ (D i).atoms
  factor : ∀ f : ι → Ω → ℝ, R.avg (fun x => ∏ i ∈ J, f i (x i)) =
    ∏ i ∈ J, (D i).avg (f i)

theorem independent_exists (z : Ω) (D : ι → FiniteLaw Ω) (J : Finset ι) :
    ∃ R, Independent D J R := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨point (fun _ => z),by constructor <;> simp⟩
  | @insert i J hi ih =>
    obtain ⟨R,hR⟩ := ih
    let X := fun y : Ω × (ι → Ω) => Function.update y.2 i y.1
    refine ⟨((D i).pair R).push X,?_,?_⟩
    · intro x hx j hj
      obtain ⟨⟨w,t⟩,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨h₁,h₂⟩ := (mem_pair _ _).mp ht
      rcases mem_insert.mp hj with rfl | hj
      · simpa [X] using h₁
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        simpa [X,hji] using hR.support t h₂ j hj
    · intro f
      rw [avg_push,prod_insert hi]
      refine Eq.trans ?_ (congrArg ((D i).avg (f i) * ·) (hR.factor f))
      dsimp only
      rw [← avg_pair_mul]
      refine avg_congr _ fun y _ => ?_
      rw [prod_insert hi]
      simp only [X,Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

namespace Independent

variable {R : FiniteLaw (ι → Ω)} (h : Independent D J R)
include h

lemma restrict {K : Finset ι} (hk : K ⊆ J) : Independent D K R := by
  refine ⟨fun x hx i hi => h.support x hx i (hk hi),fun f => ?_⟩
  have he : J.filter (· ∈ K) = K := by
    ext i
    simp only [mem_filter]
    exact and_iff_right_of_imp fun hi => hk hi
  have h₁ (i) : (D i).avg (fun ω => if i ∈ K then f i ω else 1) =
      if i ∈ K then (D i).avg (f i) else 1 := by
    by_cases hi : i ∈ K <;> simp [hi]
  have h₂ := h.factor fun i ω => if i ∈ K then f i ω else 1
  simpa only [h₁,← prod_filter,he] using h₂

lemma marginal {i : ι} (hi : i ∈ J) (f : Ω → ℝ) :
    R.avg (fun x => f (x i)) = (D i).avg f := by
  simpa only [prod_singleton] using
    (h.restrict (singleton_subset_iff.mpr hi)).factor (fun _ => f)

end Independent
end
end FirstBatch.IV.FiniteLaw
