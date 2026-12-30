import FirstBatch.IV.CLTIncrements

/-! # IV §4.3. Finite fourth-moment maximal inequality by bisection

The cut at the midpoint of each subinterval costs one fourth-moment
bound. There is no independence assumption here.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {μ v : ℝ}

lemma halves_absorb {a b D E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hba : b ≤ 2*a)
    (hd : 0 ≤ D) (he : E ≤ D) :
    D*a^2 + ((5/4)*(D*b^2) + E*a^2) ≤ D*(a+b)^2 := by
  have hb := ha.trans hab
  have hg : a^2 + ((5/4)*b^2 + a^2) ≤ (a+b)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hba hb,mul_le_mul_of_nonneg_left hab ha]
  nlinarith only [mul_le_mul_of_nonneg_left hg hd,mul_le_mul_of_nonneg_right he (sq_nonneg a)]

lemma max_power {B : ℝ} (hb : 0 ≤ B)
    (perturb : ∀ x y : ℝ, |x+y|^4 ≤ (5/4)*|x|^4 + B*|y|^4)
    {x y z : ℝ} (hy : 0 ≤ y) :
    (max x (y+|z|))^4 ≤ x^4 + ((5/4)*y^4 + B*|z|^4) := by
  rcases le_total x (y+|z|) with h|h
  · rw [max_eq_right h]
    have e := perturb y |z|
    rw [abs_of_nonneg (add_nonneg hy (abs_nonneg _)),abs_of_nonneg hy,abs_abs] at e
    exact e.trans (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

/-- Uniform in the mesh, horizon, and starting time. The random envelope
controls every integer time in the whole interval simultaneously. -/
theorem maximal_fourth (h : Absolute μ v) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M n : ℕ, 0 < M → n^3 ≤ M → ∀ a m : ℕ, a+m ≤ n →
      ∃ G : Config → ℝ, (∀ S, 0 ≤ G S) ∧
        (∀ S j, a ≤ j → j ≤ a+m → |prefixValue μ M S j - prefixValue μ M S a| ≤ G S) ∧
        (law M n).avg (fun S => (G S)^4) ≤ D*(m:ℝ)^2 := by
  obtain ⟨A,ha,hinc⟩ := increment_fourth h
  obtain ⟨B,hb,hb'⟩ := power_perturb 4
  let D := A + B*A
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hd,fun M n hM hn a m hm => ?_⟩
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    let X := prefixValue μ M
    by_cases ht : m ≤ 1
    · refine ⟨fun S => |X S (a+m) - X S a|,fun _ => abs_nonneg _,?_,?_⟩
      · intro S j h₁ h₂
        rcases (show j=a ∨ j=a+m by omega) with rfl|rfl
        · simp
        · exact le_rfl
      · refine (hinc M n hM hn a m hm).trans ?_
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hb ha)) (sq_nonneg _)
    let l := m/2
    let r := m-l
    have e : a+l+r = a+m := by unfold l r; omega
    obtain ⟨G,hg,pg,eg⟩ := ih l (by unfold l; omega) a (by unfold l; omega)
    obtain ⟨H,hh,ph,eh⟩ := ih r (by unfold r l; omega) (a+l) (by omega)
    let Z := fun S => X S (a+l) - X S a
    have ez := hinc M n hM hn a l (by omega)
    refine ⟨fun S => max (G S) (H S + |Z S|),fun S => (hg S).trans (le_max_left ..),?_,?_⟩
    · intro S j h₁ h₂
      rcases le_total j (a+l) with hl|hl
      · exact (pg _ _ h₁ hl).trans (le_max_left ..)
      · exact ((abs_sub_le _ (X S (a+l)) _).trans
          (add_le_add (ph _ _ hl (by omega)) (le_refl |Z S|))).trans (le_max_right ..)
    · calc
        _ ≤ (law M n).avg (fun S => (G S)^4 + ((5/4)*(H S)^4 + B*|Z S|^4)) :=
          FiniteLaw.avg_mono _ fun S _ => max_power hb hb' (hh S)
        _ ≤ D*(l:ℝ)^2 + ((5/4)*(D*(r:ℝ)^2) + B*(A*(l:ℝ)^2)) := by
          rw [FiniteLaw.avg_add,FiniteLaw.avg_add,FiniteLaw.avg_const_mul,FiniteLaw.avg_const_mul]
          exact add_le_add eg (add_le_add (mul_le_mul_of_nonneg_left eh (by norm_num))
            (mul_le_mul_of_nonneg_left ez hb))
        _ ≤ D*((l:ℝ)+r)^2 := by
          rw [← mul_assoc B]
          exact halves_absorb (by positivity) (by exact_mod_cast (show l ≤ r by unfold r l; omega))
            (by exact_mod_cast (show r ≤ 2*l by unfold r l; omega)) hd (le_add_of_nonneg_left ha)
        _ = _ := by rw [← Nat.cast_add,show l+r=m by omega]


end
end FirstBatch.IV.Grid
