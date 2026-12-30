import FirstBatch.V.RiskFormula

/-! # Introduction. The minimax problem with no fixed cost marginal -/

namespace FirstBatch.V
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- The same estimate has to work across all joint laws, including the
population on which no outcome ever becomes visible. -/
def globalRMS (f : Path → ℝ) (r : ℝ) :=
  ∀ (P : Measure Case) [IsProbabilityMeasure P], Quadratic (dataLaw P) (target P) r f

def globalHP (δ : ℝ) (f : Path → ℝ) (r : ℝ) :=
  ∀ (P : Measure Case) [IsProbabilityMeasure P], Accurate (dataLaw P) (target P) r δ f

def allCostRoot (D : Cap) (B : ℝ) := best (adaptive D B) globalRMS
def allCostHP (D : Cap) (B δ : ℝ) := best (adaptive D B) (globalHP δ)

lemma never_mass (D : Cap) : mass D (Measure.dirac 0) = 1 := by
  simp [mass,latent,visible]

lemma midpoint_absolute (P : Measure Case) [IsProbabilityMeasure P] :
    |1/2 - target P| ≤ 1/2 := by
  obtain ⟨h₁,h₂⟩ := target_range P
  rw [abs_le]
  constructor <;> linarith

theorem constant_global_rms : globalRMS (fun _ => 1/2) (1/2) := by
  intro P _
  refine ⟨integrable_const _,?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) (midpoint_absolute P) 2
  simpa using hh

variable {B δ : ℝ} {D : Cap}

theorem constant_global_hp (hd : 0 ≤ δ) : globalHP δ (fun _ => 1/2) (1/2) := by
  intro P _
  have e : {w : Path | |1/2 - target P| ≤ 1/2} = Set.univ :=
    Set.eq_univ_of_forall fun _ => midpoint_absolute P
  rw [Accurate,e]
  simpa using (sub_le_self (1:ℝ) hd)

lemma constant_half_mem (D : Cap) (hb : 0 ≤ B) : (fun _ => (1:ℝ)/2) ∈ adaptive D B :=
  ⟨(Plan.constant D hb (1/2)).execute⟩

/-- The assertion at the end of the introduction, for both risks.
The least favorable cost law is the point mass at the code for infinity. -/
theorem all_cost_half (D : Cap) (hb : 0 ≤ B) (hd : 0 ≤ δ) (hs : δ < 1/2) :
    allCostRoot D B = 1/2 ∧ allCostHP D B δ = 1/2 := by
  have h := adaptive_class (Measure.dirac 0) D hb
  have hm := constant_half_mem D hb
  have h₁ : ∀ f ∈ adaptive D B, ∀ r, 0 ≤ r → globalRMS f r → 1/2 ≤ r := by
    intro f hf r hr hu
    obtain ⟨p,_⟩ := h.lower f hf
    have he : UniformRMS (Measure.dirac 0) f r := fun P _ _ => hu P
    simpa only [never_mass] using p.cap_rms hr he
  have h₂ : ∀ f ∈ adaptive D B, ∀ r, 0 ≤ r → globalHP δ f r → 1/2 ≤ r := by
    intro f hf r _ hu
    obtain ⟨p,_⟩ := h.lower f hf
    have he : UniformHP (Measure.dirac 0) f r δ := fun P _ _ => hu P
    simpa only [never_mass] using p.cap_hp hs he
  have hr := best_bounds hm (by norm_num) constant_global_rms h₁
  have hp := best_bounds hm (by norm_num) (constant_global_hp hd) h₂
  exact ⟨le_antisymm hr.2 hr.1,le_antisymm hp.2 hp.1⟩

abbrev allPopulations := {P : Measure Case // IsProbabilityMeasure P}
abbrev allData (P : allPopulations) := @dataLaw P.val P.property

/-- The infimum over rules precedes the supremum over all populations. -/
theorem all_cost_root_order (D : Cap) (hb : 0 ≤ B) :
    (⨅ f ∈ adaptive D B, ⨆ P : allPopulations, rootLoss (allData P) (target P.val) f) =
      ENNReal.ofReal (1/2) := by
  rw [← (all_cost_half D hb (le_refl 0) (by norm_num)).1]
  symm
  apply best_risk_eq (C := globalRMS)
  · exact ⟨1/2,by norm_num,_,constant_half_mem D hb,constant_global_rms⟩
  intro f _ r hr
  rw [iSup_le_iff]
  exact ⟨fun h P => (quadratic_iff _ _ _ hr).mp (@h P.val P.property),
    fun h P i => (quadratic_iff _ _ _ hr).mpr (h ⟨P,i⟩)⟩

theorem all_cost_hp_order (D : Cap) (hb : 0 ≤ B) (hd : 0 ≤ δ) (hs : δ < 1/2) :
    (⨅ f ∈ adaptive D B, ⨅ r : ℝ, ⨅ _ : 0 ≤ r, ⨅ _ :
      (⨆ P : allPopulations, failProb (allData P) (target P.val) r f) ≤ ENNReal.ofReal δ,
        ENNReal.ofReal r) = ENNReal.ofReal (1/2) := by
  rw [← (all_cost_half D hb hd hs).2]
  symm
  apply best_fail_eq (C := globalHP δ)
  · exact ⟨1/2,by norm_num,_,constant_half_mem D hb,constant_global_hp hd⟩
  intro f hf r
  obtain ⟨p⟩ := hf
  rw [iSup_le_iff]
  constructor
  · intro h P
    letI := P.property
    exact (accurate_iff _ _ _ p.measurable hd).mp (h P.val)
  · intro h P i
    exact (accurate_iff _ _ _ p.measurable hd).mpr (h ⟨P,i⟩)

end
end FirstBatch.V
