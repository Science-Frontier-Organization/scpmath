import FirstBatch.IV.CLTSteps
import FirstBatch.IV.CLTMaximal

/-! # IV §4.3. Coarse mesh approximation in probability -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {μ v ε : ℝ} {M n d : ℕ}

lemma unitPath_eq (μ v : ℝ) (M n : ℕ) (S : Config) (t : ℝ) :
    unitPath μ v M n S t = prefixValue μ M S (meshTime n t) / Real.sqrt (v*n) := rfl

lemma unitPath_zero (μ v : ℝ) (M n : ℕ) (S : Config) : unitPath μ v M n S 0 = 0 := by
  rw [unitPath_eq,mesh_zero,prefix_zero,zero_div]

lemma markov_max {P : FiniteLaw Config} {G : Config → ℝ} {r c : ℝ} (hr : 0 < r)
    (h : P.avg (fun S => G S^4) ≤ c) :
    P.toMeasure.real {S | r ≤ G S} ≤ c/r^4 := by
  have sub : {S | r ≤ G S} ⊆ {S | r^4 ≤ G S^4} :=
    fun _ hS => pow_le_pow_left₀ hr.le hS _
  refine (measureReal_mono sub).trans ?_
  rw [FiniteLaw.toMeasure_real]
  exact (P.markov (fun S => G S^4) (fun _ _ => by positivity) (pow_pos hr 4)).trans
    (div_le_div_of_nonneg_right h (by positivity))

lemma scale_fourth {D : ℝ} (hd : 0 < d) (hn : 0 < n) (hv : 0 < v) (he : 0 < ε)
    (hD : 0 ≤ D) {m : ℕ} (hm : (m:ℝ) ≤ 2*(n:ℝ)/d) :
    D*(m:ℝ)^2 / (ε*Real.sqrt (v*n))^4 ≤
      (4*D / (ε^4*v^2)) / d / d := by
  calc
    _ ≤ D*(2*(n:ℝ)/d)^2 / (ε*Real.sqrt (v*n))^4 := by gcongr
    _ = _ := by
      have h₁ : Real.sqrt (v*n)^4 = (v*n)^2 := by
        rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]
      rw [mul_pow,h₁]
      field_simp
      ring

abbrev interval := Set.Icc (0:ℝ) 1

/-- An explicit probability bound uniform for n ≥ d. It controls the
oscillation within every one of the d coarse cells. -/
theorem oscillation (h : Absolute μ v) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M n d : ℕ, 0 < M → n^3 ≤ M → 0 < d → d ≤ n →
      (law M n).toMeasure.real {S | ¬ NearOn interval
        (unitPath μ v M n S) (sampled d (unitPath μ v M n S)) ε} ≤ C/d := by
  obtain ⟨D,hD,hmax⟩ := maximal_fourth h
  have hv := h.strict.2.2
  let C := 4*D/(ε^4*v^2)
  refine ⟨C,by unfold C; positivity,fun M n d hM hd hd' hn => ?_⟩
  have hn' := hd'.trans_le hn
  let l (i : Fin d) := meshTime n (leftTime d i)
  let r (i : Fin d) := meshTime n (rightTime d i)
  let m (i : Fin d) := r i-l i
  have eq (i : Fin d) : l i + m i = r i :=
    Nat.add_sub_of_le (mesh_mono n (uniform_inside d i).2.1.le)
  have ok (i : Fin d) : l i + m i ≤ n :=
    (eq i).trans_le (mesh_le n (uniform_inside d i).2.2)
  choose G hg hc hp using fun i => hmax M n hM hd (l i) (m i) (ok i)
  let R := Real.sqrt (v*n)
  have hR : 0 < R := by unfold R; positivity
  let bad (i : Fin d) := {S | ε*R ≤ G i S}
  have cost (i : Fin d) : (law M n).toMeasure.real (bad i) ≤ C/d/d :=
    (markov_max (mul_pos he hR) (hp i)).trans
      (scale_fourth hd' hn' hv he hD (mesh_width hd' hn i))
  have cover : {S | ¬ NearOn interval
      (unitPath μ v M n S) (sampled d (unitPath μ v M n S)) ε} ⊆ ⋃ i, bad i := by
    intro S hS
    by_contra hno
    apply hS
    intro t ht
    rw [sampled_eq ht _ _ (unitPath_zero ..)]
    have hu := locate hd' ht
    rcases (mesh_le d ht.2).eq_or_lt with e|e
    · have hz : knot d (meshTime d t) = t :=
        le_antisymm hu.1 (ht.2.trans_eq (by rw [e,knot_end hd']))
      rwa [hz,sub_self,abs_zero]
    let i : Fin d := ⟨meshTime d t,e⟩
    have u : l i ≤ meshTime n t := mesh_mono n hu.1
    have w : meshTime n t ≤ l i+m i := by
      rw [eq i]
      exact mesh_mono n hu.2.le
    have z : G i S < ε * R := lt_of_not_ge fun b => hno (Set.mem_iUnion.mpr ⟨i,b⟩)
    rw [unitPath_eq,unitPath_eq,← sub_div,abs_div,abs_of_pos hR,div_lt_iff₀ hR]
    exact (hc i S _ u w).trans_lt z
  refine (measureReal_mono cover).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  refine (sum_le_sum fun i _ => cost i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]


end
end FirstBatch.IV.Grid
