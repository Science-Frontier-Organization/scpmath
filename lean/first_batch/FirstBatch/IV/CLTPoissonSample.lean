import FirstBatch.IV.CLTPoissonShifts

/-! # IV §4.3. The actual càdlàg process is approximated by its sampled values in J₁ -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {n : ℕ} {s t T ε : ℝ} {e : ℝ ≃o ℝ}

lemma rounded_iff (hn : 0 < n) (ht : 0 ≤ t) :
    s ≤ knot n (meshTime n t) ↔ upward n s ≤ t := by
  have hp : (0:ℝ) < n := by positivity
  rw [knot,meshTime,upward,le_div_iff₀ hp,div_le_iff₀ hp,mul_comm s,mul_comm t,
    ← Nat.ceil_le,← Nat.le_floor_iff (mul_nonneg hp.le ht)]

lemma iso_mem (h₀ : e 0 = 0) (h₁ : e 1 = 1) (ht : t ∈ Grid.interval) :
    e t ∈ Grid.interval := ⟨h₀ ▸ e.monotone ht.1,h₁ ▸ e.monotone ht.2⟩

lemma rounded_time (hT : 0 < T) (hn : 0 < n) (h₀ : e 0 = 0) (h₁ : e 1 = 1)
    (hs : e (s/T) = upward n (s/T)) (ht : t ∈ Grid.interval) :
    s ≤ T * knot n (meshTime n (e t)) ↔ s ≤ T*t := by
  rw [mul_comm T,mul_comm T,← div_le_iff₀ hT,← div_le_iff₀ hT,
    rounded_iff hn (iso_mem h₀ h₁ ht).1,← hs,e.le_iff_le]

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω}

def sampleY (A : ℕ → Ω → Cloud) (μ v T : ℝ) (n : ℕ) (ω : Ω) : Trajectory := fun t =>
  (F A ω (T * knot n (min (meshTime n t) n)) - μ*(T*t)) / Real.sqrt (v*T)

lemma rounded_F (hc : coherent A ω) (hT : 0 < T) {L : ℕ} (hL : T < L)
    (hn : 0 < n) (h₀ : e 0 = 0) (h₁ : e 1 = 1)
    (hs : ∀ p ∈ A L ω, e (p.2/T) = upward n (p.2/T)) (ht : t ∈ Grid.interval) :
    F A ω (T * knot n (meshTime n (e t))) = F A ω (T*t) := by
  have h := iso_mem h₀ h₁ ht
  have h₂ := (locate hn h).1.trans h.2
  rw [F,F,logZ_window hc ((mul_le_of_le_one_right hT.le h₂).trans_lt hL),
    logZ_window hc ((mul_le_of_le_one_right hT.le ht.2).trans_lt hL)]
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [rounded_time hT hn h₀ h₁ (hs p hp) ht]

theorem sample_near (hc : coherent A ω) (hv : ∀ N, ∀ p ∈ A N ω, p ∈ triangle N)
    (μ v : ℝ) (hT : 0 < T) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, J1Near (sampleY A μ v T n ω) (Y A μ v T ω) ε := by
  obtain ⟨L,hL⟩ := exists_nat_gt T
  let S := insert 0 (insert 1 ((A L ω).image (fun p => p.2/T)))
  have hS : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    simp only [S,mem_insert,mem_image] at hx
    rcases hx with rfl|rfl|⟨p,hp,rfl⟩
    · exact le_rfl
    · norm_num
    · obtain ⟨a,b,_⟩ := hv L p hp
      exact div_nonneg (a.trans b.le) hT.le
  let c := |μ*T/Real.sqrt (v*T)|
  have hp : 0 ≤ c := abs_nonneg _
  let δ := ε/(c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ ε := div_le_self he.le (by linarith)
  filter_upwards [eventually_gt_atTop 0,
    align_times S hS (by simp [S]) (by simp [S]) hδ] with n hn ha
  obtain ⟨e,h₀,h₁,ht,hs⟩ := ha
  have hx (p) (h : p ∈ A L ω) : e (p.2/T) = upward n (p.2/T) :=
    hs _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ h)))
  refine ⟨e,h₀,h₁,ht.mono hδ',?_⟩
  intro t hu
  have hw : sampleY A μ v T n ω (e t) - Y A μ v T ω t =
      μ*T/Real.sqrt (v*T) * (t-e t) := by
    rw [Y,sampleY,min_eq_left (mesh_le _ (iso_mem h₀ h₁ hu).2),rounded_F hc hT hL hn h₀ h₁ hx hu]
    ring
  rw [Function.comp_apply,hw,abs_mul,abs_sub_comm t]
  have hi : |e t-t| < δ := ht t hu
  have h₃ := (lt_div_iff₀ (by linarith : 0 < c+1)).mp hi
  change c * |e t - t| < ε
  nlinarith [abs_nonneg (e t-t)]


end
end FirstBatch.IV.Poisson
