import FirstBatch.V.Information
import FirstBatch.V.CapLower
import FirstBatch.V.GroupPlan

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real

/-- Infimum of uniformly attainable radii. The same f has to work
against every compatible population. The definition automatically
excludes an infinite second moment from any finite quadratic bound. -/
def best {Ω : Type*} (A : Set (Ω → ℝ)) (criterion : (Ω → ℝ) → ℝ → Prop) :=
  sInf {r | 0 ≤ r ∧ ∃ f ∈ A, criterion f r}

theorem best_bounds {Ω : Type*} {A : Set (Ω → ℝ)} {C : (Ω → ℝ) → ℝ → Prop}
    {f : Ω → ℝ} {l u : ℝ} (hf : f ∈ A) (hu : 0 ≤ u) (h : C f u)
    (low : ∀ g ∈ A, ∀ r, 0 ≤ r → C g r → l ≤ r) :
    l ≤ best A C ∧ best A C ≤ u := by
  let S := {r | 0 ≤ r ∧ ∃ g ∈ A, C g r}
  have p : u ∈ S := ⟨hu,f,hf,h⟩
  refine ⟨le_csInf (show S.Nonempty from ⟨u,p⟩) ?_,csInf_le ⟨0,fun _ ht => ht.1⟩ p⟩
  rintro r ⟨hr,g,hg,hc⟩
  exact low g hg r hr hc

/-- The result is independent of the choice between the information
models. It holds for every class containing the explicitly executable
plans and included in the oracle's expected-budget class. -/
structure Between (F : Measure ℕ) (D : Cap) (B : ℝ) (A : Set (Path → ℝ)) : Prop where
  upper : ∀ f, Plan D B f → f ∈ A
  lower : ∀ f ∈ A, ∃ p : Purchase D f, p.Works F B

def allAllocations (D : Cap) (B : ℝ) := {f | Nonempty (Allocation D B f)}
def allPlans (D : Cap) (B : ℝ) := {f | Nonempty (Plan D B f)}
def oracleClass (F : Measure ℕ) (D : Cap) (B : ℝ) :=
  {f | ∃ p : Purchase D f, p.Works F B}

theorem allocation_class (F : Measure ℕ) (D : Cap) (B : ℝ) :
    Between F D B (allAllocations D B) where
  upper _ p := ⟨p.allocation⟩
  lower _ h := by
    obtain ⟨p⟩ := h
    exact ⟨p.oracle,p.oracle.works_of_bound F p.bounded⟩

theorem oracle_class (F : Measure ℕ) (D : Cap) (B : ℝ) :
    Between F D B (oracleClass F D B) where
  upper f p := (allocation_class F D B).lower f ⟨p.allocation⟩
  lower _ h := h

theorem plans_class (F : Measure ℕ) (D : Cap) (B : ℝ) :
    Between F D B (allPlans D B) where
  upper _ p := ⟨p⟩
  lower _ h := h.elim fun p => (oracle_class F D B).upper _ p

def rootRisk (F : Measure ℕ) (A : Set (Path → ℝ)) := best A (UniformRMS F)
def hpRisk (F : Measure ℕ) (A : Set (Path → ℝ)) (δ : ℝ) :=
  best A (fun f r => UniformHP F f r δ)
def benchmark (F : Measure ℕ) (D : Cap) (b : ℝ) := rate b F + mass D F

variable {F : Measure ℕ} [IsProbabilityMeasure F] {D : Cap} {B δ : ℝ} {A : Set (Path → ℝ)}

theorem rms_uniform (F : Measure ℕ) (D : Cap) (hb : 0 < B) :
    UniformRMS F (estimate D B) (5*rate B F+mass D F) := by
  intro P _ e
  subst F
  exact of_rms _ (estimate_meas _ _) (estimate_range _ _) (rms_upper P D hb)

theorem hp_uniform (F : Measure ℕ) (D : Cap) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    UniformHP F (hpEstimate D B δ) (bound D B δ F/2) δ := by
  intro P _ e
  subst F
  exact within_push (grid_law (experiment P)) (point_meas D B hd hs)
    (hp_upper P D hb hd hs)

theorem root_bounds (cls : Between F D B A) (hb : 0 < B) :
    benchmark F D B / 130 ≤ rootRisk F A ∧ rootRisk F A ≤ 5*rate B F+mass D F := by
  have pos := (rate_range F B).1
  have q := (mass_range F D).1
  refine best_bounds (cls.upper _ (rmsPlan D hb)) (by positivity) (rms_uniform F D hb) ?_
  intro f hf r hr g
  obtain ⟨p,w⟩ := cls.lower _ hf
  have u := p.cap_rms hr g
  have v := p.corollary31 hb hr w g
  have a : √(10:ℝ) ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
  unfold benchmark
  linarith [mul_le_mul_of_nonneg_right a hr]

theorem hp_bounds (cls : Between F D B A) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    benchmark F D (B/confidenceLog δ) / 34 ≤ hpRisk F A δ ∧
    hpRisk F A δ ≤ bound D B δ F/2 := by
  have pos := (rate_range F (B/confidenceLog δ)).1
  have q := (mass_range F D).1
  apply best_bounds (cls.upper _ (hpPlan D hb hd hs)) (by unfold bound; positivity)
    (hp_uniform F D hb hd hs)
  intro f hf r hr g
  obtain ⟨p,w⟩ := cls.lower _ hf
  have u := p.cap_hp (by linarith : δ < 1/2) g
  have v := p.proposition31 hb hd hs w g
  unfold benchmark
  linarith

/-- (2.3) and (2.4) simultaneously. Constants are explicit and independent
of the cap, marginal, confidence level and budget (even real budgets). -/
theorem theorem21 (cls : Between F D B A) (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10) :
    benchmark F D B / 130 ≤ rootRisk F A ∧
    rootRisk F A ≤ 5 * benchmark F D B ∧
    benchmark F D (B/confidenceLog δ) / 130 ≤ hpRisk F A δ ∧
    hpRisk F A δ ≤ 1331205 * benchmark F D (B/confidenceLog δ) := by
  have r := root_bounds cls hb
  have p := hp_bounds cls hb hd hs
  have x := (rate_range F (B/confidenceLog δ)).1
  have y := (mass_range F D).1
  unfold benchmark at r p ⊢
  unfold bound at p
  exact ⟨r.1,by linarith,by linarith,by linarith⟩

omit [IsProbabilityMeasure F] in
theorem sharp_length {I : Path → Band} {L : ℝ}
    (hl : 0 ≤ L) (hI : (fun w => midpoint (I w)) ∈ A)
    (h : ∀ (P : Measure Case) [IsProbabilityMeasure P], marginal P = F →
      1-δ ≤ (dataLaw P).real {w | succeeds (target P) L (I w)}) :
    2 * hpRisk F A δ ≤ L := by
  have c : UniformHP F (fun w => midpoint (I w)) (L/2) δ := by
    intro P _ e
    refine (h P e).trans (measureReal_mono ?_)
    intro w hw
    exact (midpoint_bound hw.1).trans (div_le_div_of_nonneg_right hw.2 (by norm_num))
  have g := best_bounds (C:=fun f r => UniformHP F f r δ) hI (by positivity : 0 ≤ L/2)
    c (l:=0) (fun _ _ _ hr _ => hr)
  exact (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp g.2

#print axioms theorem21

end
end FirstBatch.V
