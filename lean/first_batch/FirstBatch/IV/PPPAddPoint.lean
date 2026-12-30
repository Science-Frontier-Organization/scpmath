import FirstBatch.IV.PPPAddObservable
import FirstBatch.IV.PPPAddStrip

/-! # The exact effect of inserting one interval, (3.30)–(3.34) -/

namespace FirstBatch.IV.Poisson.AddOne
open MeasureTheory ProbabilityTheory Finset Real
open scoped Classical
noncomputable section

def number (s t : ℝ) (C : Cloud) := countPacks pairwiseFit (windowPoints s t C)
def gain (T : ℝ) (z : Plane) (C : Cloud) := H 0 T (insert z C) - H 0 T C
def Q (T : ℝ) (z : Plane) (C : Cloud) := H 0 T C - H 0 z.1 C - H z.2 T C
def g (q : ℝ) := Real.log (1 + Real.exp (-q))

lemma number_pos (s t : ℝ) (C : Cloud) : 0 < number s t C := countPacks_pos _ _
lemma exp_H (s t : ℝ) (C : Cloud) : Real.exp (H s t C) = number s t C :=
  Real.exp_log (by exact_mod_cast number_pos s t C)
lemma fit_sym : Symmetric pairwiseFit := fun _ _ h => h.symm

variable {T : ℝ} {z : Plane}

lemma separated_union (hz : z ∈ strip T) (C : Cloud) :
    countPacks pairwiseFit (windowPoints 0 z.1 C ∪ windowPoints z.2 T C) =
      number 0 z.1 C * number z.2 T C := by
  apply countPacks_union fit_sym
  · refine Finset.disjoint_left.mpr fun p h k => ?_
    exact (not_le.mpr hz.2.1)
      (((mem_filter.mp k).2.1.trans (mem_filter.mp h).2.2.1.le).trans (mem_filter.mp h).2.2.2)
  · intro p hp q hq
    exact Or.inl ((mem_filter.mp hp).2.2.2.trans (hz.2.1.le.trans (mem_filter.mp hq).2.1))

lemma compatibility (hz : z ∈ strip T) (C : Cloud) :
    (windowPoints 0 T C).filter (pairwiseFit z) =
      windowPoints 0 z.1 C ∪ windowPoints z.2 T C := by
  ext p
  simp only [mem_filter,mem_union,windowPoints,pairwiseFit]
  constructor
  · rintro ⟨⟨hp,ha,hb,hc⟩,hd | hd⟩
    · exact Or.inr ⟨hp,hd,hb,hc⟩
    · exact Or.inl ⟨hp,ha,hb,hd⟩
  · rintro (⟨hp,ha,hb,hc⟩ | ⟨hp,ha,hb,hc⟩)
    · exact ⟨⟨hp,ha,hb,hc.trans (hz.2.1.le.trans hz.2.2.1.le)⟩,Or.inr hc⟩
    · exact ⟨⟨hp,hz.1.le.trans (hz.2.1.le.trans ha),hb,hc⟩,Or.inl ha⟩

theorem eq331 (hz : z ∈ strip T) {C : Cloud} (hn : z ∉ C) :
    number 0 T (insert z C) = number 0 T C + number 0 z.1 C * number z.2 T C := by
  have he : windowPoints 0 T (insert z C) = insert z (windowPoints 0 T C) := by
    rw [windowPoints,windowPoints,filter_insert,if_pos ⟨hz.1.le,hz.2.1,hz.2.2.1.le⟩]
  have hnot : z ∉ windowPoints 0 T C := fun h => hn (mem_filter.mp h).1
  rw [number,he,countPacks_insert fit_sym hnot,
    compatibility hz,separated_union hz]
  rfl

lemma Q_nonneg (hz : z ∈ strip T) (C : Cloud) : 0 ≤ Q T z C := by
  have h : windowPoints 0 z.1 C ∪ windowPoints z.2 T C ⊆ windowPoints 0 T C := by
    rw [← compatibility hz]
    exact filter_subset _ _
  have h₁ := countPacks_mono pairwiseFit h
  rw [separated_union hz] at h₁
  have h₂ : H 0 z.1 C + H z.2 T C ≤ H 0 T C := by
    rw [← Real.exp_le_exp,Real.exp_add,exp_H,exp_H,exp_H]
    exact_mod_cast h₁
  unfold Q
  linarith

lemma g_pos (q : ℝ) : 0 < g q :=
  Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))

lemma g_anti : Antitone g := by
  intro a b hab
  exact Real.log_le_log (by positivity)
    (add_le_add le_rfl (Real.exp_le_exp.mpr (neg_le_neg hab)))

theorem eq332 (hz : z ∈ strip T) {C : Cloud} (hn : z ∉ C) :
    gain T z C = g (Q T z C) := by
  apply Real.exp_injective
  rw [gain,g,Real.exp_log (by positivity),Real.exp_sub,exp_H,exp_H,eq331 hz hn,
    Nat.cast_add,Nat.cast_mul,Q,show -(H 0 T C - H 0 z.1 C - H z.2 T C) =
      H 0 z.1 C + H z.2 T C - H 0 T C by ring,Real.exp_sub,Real.exp_add,exp_H,exp_H,exp_H]
  rw [add_div,div_self (by exact_mod_cast (number_pos 0 T C).ne')]

lemma gain_nonneg (hz : z ∈ strip T) (C : Cloud) : 0 ≤ gain T z C := by
  by_cases hn : z ∈ C
  · simp [gain,hn]
  exact (eq332 hz hn).symm ▸ (g_pos _).le

lemma gain_le (hz : z ∈ strip T) (C : Cloud) : gain T z C ≤ Real.log 2 := by
  by_cases hn : z ∈ C
  · simpa [gain,hn] using Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  rw [eq332 hz hn]
  simpa [g,one_add_one_eq_two] using g_anti (Q_nonneg hz C)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → Cloud}
    {ρ : Measure Plane}

theorem eq332_ae (h : Process P A ρ) (hz : z ∈ strip T) (N : ℕ) :
    ∀ᵐ ω ∂P, gain T z (A N ω) = g (Q T z (A N ω)) := by
  filter_upwards [h.clear z.1] with ω hw
  exact eq332 hz (fun he => (hw N z he).1 rfl)

theorem Q_decomposition (h : Process P A ρ) (hz : z ∈ strip T) :
    ∀ᵐ ω ∂P, Q T z (A (level T) ω) =
      defect A ω 0 z.2 T + defect A ω 0 z.1 z.2 + logZ A ω z.1 z.2 := by
  filter_upwards [h.consistent] with ω hw
  have hx : z.1 < level T := hz.2.1.trans (hz.2.2.1.trans (level_lt T))
  have hy : z.2 < level T := hz.2.2.1.trans (level_lt T)
  rw [Q,defect,defect,logZ_window hw (level_lt T),logZ_window hw hy,
    logZ_window hw (level_lt T),logZ_window hw hx,logZ_window hw hy]
  unfold H
  ring

end
end FirstBatch.IV.Poisson.AddOne
