import FirstBatch.IV.FiniteProduct

/-! # Factorization against an arbitrary observable of the other slots -/

open Finset
open scoped Classical

namespace FirstBatch.IV.FiniteLaw
noncomputable section

variable {Ω ι : Type*} {J K : Finset ι} {i : ι}
  {D : ι → FiniteLaw Ω} {R : FiniteLaw (ι → Ω)}

/-- The indicator of a cylinder is the product of its coordinate indicators. -/
lemma restrict_indicator (K : Finset ι) (x y : ι → Ω) :
    (if K.restrict x = K.restrict y then (1:ℝ) else 0) =
      ∏ j ∈ K, if x j = y j then (1:ℝ) else 0 := by
  by_cases h : K.restrict x = K.restrict y
  · rw [if_pos h]
    exact (prod_eq_one fun j hj => if_pos (congrFun h ⟨j,hj⟩)).symm
  · rw [if_neg h]
    have hn : ∃ j ∈ K, x j ≠ y j := by
      by_contra! he
      exact h (funext fun j => he j j.property)
    obtain ⟨j,hj,hj'⟩ := hn
    exact (prod_eq_zero hj (if_neg hj')).symm

namespace Independent

variable (h : Independent D J R)
include h

lemma factor_with (hi : i ∈ J) (hk : K ⊆ J) (hn : i ∉ K)
    (f : Ω → ℝ) (g : ι → Ω → ℝ) :
    R.avg (fun x => f (x i) * ∏ j ∈ K, g j (x j)) =
      (D i).avg f * R.avg (fun x => ∏ j ∈ K, g j (x j)) := by
  let F (j : ι) := if j = i then f else g j
  have h₁ := (h.restrict (insert_subset_iff.mpr ⟨hi,hk⟩)).factor F
  have he : F i = f := if_pos rfl
  have h₃ (j) (hj : j ∈ K) : F j = g j := if_neg (fun e : j = i => hn (e ▸ hj))
  rw [prod_insert hn,he] at h₁
  rw [(h.restrict hk).factor g]
  refine Eq.trans ?_ (h₁.trans ?_)
  · apply avg_congr
    intro x _
    rw [prod_insert hn,he]
    exact congrArg (f (x i) * ·) (prod_congr rfl fun j hj => by rw [h₃ j hj])
  · exact congrArg ((D i).avg f * ·) (prod_congr rfl fun j hj => by rw [h₃ j hj])

lemma factor_restrict (hi : i ∈ J) (hk : K ⊆ J) (hn : i ∉ K)
    (f : Ω → ℝ) (g : (K → Ω) → ℝ) :
    R.avg (fun x => f (x i) * g (K.restrict x)) =
      (D i).avg f * R.avg (fun x => g (K.restrict x)) := by
  let T := R.atoms.image (fun x => K.restrict x)
  have hx (x) (h : x ∈ R.atoms) : K.restrict x ∈ T := mem_image_of_mem _ h
  have he (x) (h : x ∈ R.atoms) : g (K.restrict x) =
      ∑ y ∈ T, (if K.restrict x = y then 1 else 0) * g y := by
    simp [ite_mul,hx x h]
  have h₁ : R.avg (fun x => f (x i) * g (K.restrict x)) =
      R.avg (fun x => ∑ y ∈ T, (f (x i) * (if K.restrict x = y then 1 else 0)) * g y) := by
    exact R.avg_congr fun x h => by rw [he x h]; simp only [mul_sum,mul_assoc]
  rw [h₁,← R.branch_sum (fun x => K.restrict x) hx g,mul_sum,
    avg_sum R T (fun y x => f (x i) * (if K.restrict x = y then 1 else 0) * g y)]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  rw [avg_mul_const,← mul_assoc]
  have hb : R.branch (fun x => K.restrict x) (K.restrict z) =
      R.avg (fun x => ∏ j ∈ K, if x j = z j then 1 else 0) := by
    apply R.avg_congr
    intro x _
    by_cases he' : K.restrict x = K.restrict z <;> simp [← restrict_indicator,he']
  rw [hb]
  simp only [restrict_indicator]
  exact congrArg (· * g (K.restrict z))
    (h.factor_with hi hk hn f (fun j w => if w = z j then 1 else 0))

lemma factor_sum (hi : i ∈ J) (hk : K ⊆ J) (hn : i ∉ K)
    (f : Ω → ℝ) (g : ι → Ω → ℝ) (u : ℝ → ℝ) :
    R.avg (fun x => f (x i) * u (∑ j ∈ K, g j (x j))) =
      (D i).avg f * R.avg (fun x => u (∑ j ∈ K, g j (x j))) := by
  have he := h.factor_restrict hi hk hn f
    (fun t => u (∑ j ∈ K.attach, g j.val (t j)))
  have hs (x : ι → Ω) : (∑ i ∈ K.attach, g i.val (x i.val)) = ∑ j ∈ K, g j (x j) :=
    sum_attach K (fun j => g j (x j))
  simpa only [Finset.restrict, hs] using he

end Independent
end
end FirstBatch.IV.FiniteLaw
