import FirstBatch.IV.Refinement
import FirstBatch.IV.Rates

/-! # Uniform second-moment errors under refinement -/

open Finset

namespace FirstBatch.IV
noncomputable section

namespace FiniteLaw

variable {Ω : Type*} (P : FiniteLaw Ω) {X Y : Ω → ℝ} {D : ℝ}

lemma mean_compare (hd : 0 ≤ D) (h : P.avg (fun ω => (X ω-Y ω)^2) ≤ D^2) :
    |P.avg X - P.avg Y| ≤ D := by
  have he := P.var_nonneg (fun ω => X ω - Y ω)
  rw [var_def,avg_sub] at he
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith) hd

lemma var_compare (hd : 0 ≤ D) (h : P.avg (fun ω => (X ω-Y ω)^2) ≤ D^2) :
    |P.var X - P.var Y| ≤ D^2 + 2*D*Real.sqrt (P.var Y) := by
  let Z := fun ω => X ω - Y ω
  have h₁ := (P.var_le_second Z).trans h
  have h₂ := (P.cov_sq_le Y Z).trans (mul_le_mul_of_nonneg_left h₁ (P.var_nonneg Y))
  have h₃ := Real.abs_le_sqrt h₂
  rw [Real.sqrt_mul (P.var_nonneg _),Real.sqrt_sq hd,abs_le] at h₃
  have h₄ : P.var X = P.var Y + P.var Z + 2 * P.cov Y Z := by
    rw [← var_add]
    exact var_congr fun ω _ => by unfold Z; ring
  rw [h₄,abs_le]
  constructor <;> linarith [P.var_nonneg Z,h₃.1,h₃.2,sq_nonneg D]

end FiniteLaw

namespace Grid

variable {M n k : ℕ}

lemma cube_le (h : n^3 ≤ M) : n ≤ M := by
  rcases eq_or_ne n 0 with he | hn
  · omega
  · exact le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) n) h

lemma diag_sq (hk : 0 < k) (hM : 0 < M) (h : n^3 ≤ M) :
    (law (M*k) n).avg (fun S => ((diagonal (group k) S).card:ℝ)^2) ≤ 9 := by
  have h₁ : (n:ℝ)/M ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast cube_le h)
  have h₂ := (diagonal_refine hk hM n).trans h₁
  have hn : 0 ≤ ∑ i ∈ diagonal (group k) (window 0 (n*(M*k))), (base (M*k) i:ℝ) :=
    sum_nonneg fun i _ => (base (M*k) i).property.1
  refine (diagonal_moment (group k) _ _ 2).trans ?_
  norm_num
  nlinarith

lemma collision_sq (hk : 0 < k) (hM : 0 < M) (h : n^3 ≤ M) :
    (law (M*k) n).avg (fun S => (collisions (touch (ends (group k))) S)^2) ≤ 52^2 := by
  let A := window 0 (n*(M*k))
  have h₁ (i) (hi : i ∈ range (n*M)) :
      intensity (ends (group k)) (base (M*k)) A i ≤ 2 := by
    refine (intensity_refine hk M n i hi).trans ?_
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact cube_le h
  have h₂ : ∑ i ∈ range (n*M), (intensity (ends (group k)) (base (M*k)) A i)^2 ≤ 4 := by
    refine (intensity_sq_refine hk hM n).trans ?_
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact_mod_cast h
  have h₃ := endpoint_moment (ends (group k)) (base (M*k)) A
    (ends_subset _ (fun _ hi => group_lt hk hi) (Subset.refl _))
    (fun e _ => ends_card _ e) (by norm_num) h₁ h₂ 2
  exact h₃.trans (by norm_num)

lemma spoiled_sq (φ : ℕ → ℕ) (S : Config) :
    ((spoiled φ S).card:ℝ)^2 ≤ 2 * (((diagonal φ S).card:ℝ)^2 +
      (collisions (touch (ends φ)) S)^2) := by
  have h : ((spoiled φ S).card:ℝ) ≤
      (diagonal φ S).card + (collisions (touch (ends φ)) S) := by
    refine le_trans ?_ (add_le_add le_rfl (damaged_le _ _))
    unfold spoiled
    exact_mod_cast card_union_le _ _
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  nlinarith [sq_nonneg (((diagonal φ S).card:ℝ) - collisions (touch (ends φ)) S)]

theorem refinement_error (hk : 0 < k) (hM : 0 < M) (h : n^3 ≤ M) :
    (law (M*k) n).avg (fun S => (F S - F (down M n k S))^2) ≤ 75^2 := by
  have h₁ (S) (hS : S ∈ (law (M*k) n).atoms) :
      (F S - F (down M n k S))^2 ≤ 2 * (((diagonal (group k) S).card:ℝ)^2 +
        (collisions (touch (ends (group k))) S)^2) := by
    have hs : S ⊆ window 0 (n*(M*k)) := (bits_atoms _).mp hS
    have he := project_loss _ (group_mono k) hs
      (clean_remaining _ (group_mono k) (fun _ hi => group_lt hk hi) hs)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (by positivity) he 2).trans (spoiled_sq _ _)
  refine ((law (M*k) n).avg_mono h₁).trans ?_
  rw [FiniteLaw.avg_const_mul, FiniteLaw.avg_add]
  linarith [diag_sq hk hM h,collision_sq hk hM h]

theorem mean_refine (hk : 0 < k) (hM : 0 < M) (h : n^3 ≤ M) :
    |mean (M*k) n - mean M n| ≤ 75 := by
  have h₁ := FiniteLaw.mean_compare (law (M*k) n) (by norm_num) (refinement_error hk hM h)
  rw [avg_down hk] at h₁
  exact h₁

theorem variance_refine (hk : 0 < k) (hM : 0 < M) (h : n^3 ≤ M) :
    |variance (M*k) n - variance M n| ≤ 75^2 + 150000*Real.sqrt n := by
  have h₁ := FiniteLaw.var_compare (law (M*k) n) (by norm_num) (refinement_error hk hM h)
  have h₂ : (law (M*k) n).var (fun S => F (down M n k S)) = variance M n :=
    FiniteLaw.var_of_law fun f => avg_down hk M n (fun S => f (F S))
  rw [h₂] at h₁
  have hs : Real.sqrt (variance M n) ≤ 1000*Real.sqrt n := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [variance_linear hM n]⟩
  exact h₁.trans (by linarith)

end Grid
end
end FirstBatch.IV
