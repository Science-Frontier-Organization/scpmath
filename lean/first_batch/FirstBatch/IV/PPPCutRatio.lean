import FirstBatch.IV.PPPAddPoint

/-! # Equations (3.6)–(3.8) for an arbitrary finite configuration

The cut may coincide with an endpoint. Half-open intervals may meet at
their endpoints. We keep a general left boundary throughout.
-/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory Finset Real AddOne
open scoped Classical
noncomputable section

def crossing (s u t : ℝ) : Set Plane := {z | s ≤ z.1 ∧ z.1 < u ∧ u < z.2 ∧ z.2 ≤ t}
def crossers (s u t : ℝ) (C : Cloud) := C.filter (· ∈ crossing s u t)
def ratio (s u t : ℝ) (C : Cloud) (z : Plane) :=
  ((number s z.1 C:ℝ) * number z.2 t C) / ((number s u C:ℝ) * number u t C)
def R (s u t : ℝ) (C : Cloud) := ∑ z ∈ crossers s u t C, ratio s u t C z

variable {s u t a b : ℝ} {C : Cloud} {z : Plane}

lemma count_union (s t : ℝ) (hab : a ≤ b) (C : Cloud) :
    countPacks pairwiseFit (windowPoints s a C ∪ windowPoints b t C) =
      number s a C * number b t C := by
  refine countPacks_union fit_sym (Finset.disjoint_left.mpr ?_) ?_
  · intro p hp hq
    obtain ⟨_,_,h₁,h₂⟩ := mem_filter.mp hp
    exact (not_lt_of_ge ((h₂.trans hab).trans (mem_filter.mp hq).2.1)) h₁
  · intro p hp q hq
    exact Or.inl ((mem_filter.mp hp).2.2.2.trans (hab.trans (mem_filter.mp hq).2.1))

lemma exterior (hz : z ∈ crossing s u t) (C : Cloud) :
    (windowPoints s u C ∪ windowPoints u t C).filter (pairwiseFit z) =
      windowPoints s z.1 C ∪ windowPoints z.2 t C := by
  obtain ⟨hs,hx,hy,ht⟩ := hz
  ext p
  simp only [windowPoints,mem_filter,mem_union,pairwiseFit]
  constructor
  · rintro ⟨(⟨hp,ha,hb,hc⟩|⟨hp,ha,hb,hc⟩),hd|hd⟩
    · linarith
    · exact Or.inl ⟨hp,ha,hb,hd⟩
    · exact Or.inr ⟨hp,hd,hb,hc⟩
    · linarith
  · rintro (⟨hp,ha,hb,hc⟩|⟨hp,ha,hb,hc⟩)
    · exact ⟨Or.inl ⟨hp,ha,hb,hc.trans hx.le⟩,Or.inr hc⟩
    · exact ⟨Or.inr ⟨hp,hy.le.trans ha,hb,hc⟩,Or.inl ha⟩

/-- The revised (2.9), specialised to planar clouds. -/
theorem split (hs : s ≤ u) (ht : u ≤ t) (C : Cloud) :
    number s t C = number s u C * number u t C +
      ∑ z ∈ crossers s u t C, number s z.1 C * number z.2 t C := by
  let B := windowPoints s u C ∪ windowPoints u t C
  have e : windowPoints s t C = B ∪ crossers s u t C := by
    ext p
    simp only [B,windowPoints,crossers,crossing,Set.mem_setOf_eq,mem_filter,mem_union]
    constructor
    · rintro ⟨hp,hx,hy,hz⟩
      rcases le_or_gt p.2 u with h|h
      · exact Or.inl (Or.inl ⟨hp,hx,hy,h⟩)
      rcases le_or_gt u p.1 with h'|h'
      · exact Or.inl (Or.inr ⟨hp,h',hy,hz⟩)
      · exact Or.inr ⟨hp,hx,h',h,hz⟩
    · rintro ((⟨hp,hx,hy,hz⟩|⟨hp,hx,hy,hz⟩)|⟨hp,hx,hy,hz,hw⟩)
      · exact ⟨hp,hx,hy,hz.trans ht⟩
      · exact ⟨hp,hs.trans hx,hy,hz⟩
      · exact ⟨hp,hx,hy.trans hz,hw⟩
  have d : Disjoint B (crossers s u t C) := by
    apply Finset.disjoint_left.mpr
    intro p hp hc
    have h := (mem_filter.mp hc).2
    rcases mem_union.mp hp with e|e
    · exact (not_le_of_gt h.2.2.1) (mem_filter.mp e).2.2.2
    · exact (not_le_of_gt h.2.1) (mem_filter.mp e).2.1
  have g : ∀ p ∈ crossers s u t C, ∀ q ∈ crossers s u t C, ¬pairwiseFit p q := by
    intro p hp q hq
    have x := (mem_filter.mp hp).2
    have y := (mem_filter.mp hq).2
    exact not_or.mpr ⟨not_le_of_gt (y.2.1.trans x.2.2.1),not_le_of_gt (x.2.1.trans y.2.2.1)⟩
  rw [number,e,countPacks_choices fit_sym d g]
  refine congrArg₂ (· + ·) (count_union s t le_rfl C) (sum_congr rfl ?_)
  intro p hp
  have h := (mem_filter.mp hp).2
  rw [show B.filter (pairwiseFit p) = _ from exterior h C]
  exact count_union s t (h.2.1.trans h.2.2.1).le C

lemma supermul (hs : s ≤ u) (ht : u ≤ t) (C : Cloud) :
    number s u C * number u t C ≤ number s t C := by
  rw [split hs ht]
  exact Nat.le_add_right _ _

lemma real_pos (s t : ℝ) (C : Cloud) : 0 < (number s t C:ℝ) := by
  exact_mod_cast number_pos s t C

theorem eq36 (hs : s ≤ u) (ht : u ≤ t) (C : Cloud) :
    (number s t C:ℝ) = (number s u C:ℝ) * number u t C * (1 + R s u t C) := by
  rw [split hs ht,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,mul_add,mul_one,R,Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl ?_)
  intro p _
  rw [Nat.cast_mul,ratio,mul_div_cancel₀ _ (mul_pos (real_pos ..) (real_pos ..)).ne']

theorem eq37 (hs : s ≤ u) (ht : u ≤ t) (C : Cloud) :
    Real.exp (H s t C - H s u C - H u t C) = 1 + R s u t C := by
  rw [sub_sub,Real.exp_sub,Real.exp_add,exp_H,exp_H,exp_H,eq36 hs ht,
    mul_div_cancel_left₀ _ (mul_pos (real_pos ..) (real_pos ..)).ne']

theorem eq38 (hz : z ∈ crossing s u t) (C : Cloud) :
    ratio s u t C z ≤ 1 / ((number z.1 u C:ℝ) * number u z.2 C) := by
  have a : (number s z.1 C:ℝ) * number z.1 u C ≤ number s u C := by
    exact_mod_cast supermul hz.1 hz.2.1.le C
  have b : (number u z.2 C:ℝ) * number z.2 t C ≤ number u t C := by
    exact_mod_cast supermul hz.2.2.1.le hz.2.2.2 C
  rw [ratio,div_le_div_iff₀ (mul_pos (real_pos ..) (real_pos ..))
    (mul_pos (real_pos ..) (real_pos ..)),one_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul a b (by positivity) (by positivity))

lemma D_le_R (hs : s ≤ u) (ht : u ≤ t) (C : Cloud) :
    H s t C - H s u C - H u t C ≤ R s u t C := by
  have h := Real.add_one_le_exp (H s t C - H s u C - H u t C)
  rw [eq37 hs ht] at h
  linarith

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω} {N : ℕ}

theorem eq37_window (h : coherent A ω) (hs : s ≤ u) (ht : u ≤ t) (hn : t < N) :
    Real.exp (defect A ω s u t) = 1 + R s u t (A N ω) := by
  rw [defect,logZ_window h hn,logZ_window h (ht.trans_lt hn),logZ_window h hn]
  exact eq37 hs ht (A N ω)

end
end FirstBatch.IV.Poisson.Cut
