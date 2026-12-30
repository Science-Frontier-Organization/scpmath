import FirstBatch.IV.CLTPoissonSample

/-! # The bounded J₁ metric on D[0,1]

Use the time-change definition of the J₁ topology. The distance is
truncated at one. For separation at t < 1 we evaluate to the right of t
so that both paths can use right continuity, irrespective of jumps at t.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


variable {f g u w : Trajectory} {r s : ℝ}

lemma j1_change (h : J1Near f g r) (hf : Set.EqOn f u Grid.interval)
    (hg : Set.EqOn g w Grid.interval) : J1Near u w r := by
  obtain ⟨e,h₀,h₁,he,hh⟩ := h
  refine ⟨e,h₀,h₁,he,?_⟩
  intro t ht
  rw [Function.comp_apply,← hf (iso_mem h₀ h₁ ht),← hg ht]
  exact hh t ht

lemma j1_of_near (hr : 0 < r) (h : NearOn Grid.interval f g r) : J1Near f g r :=
  ⟨OrderIso.refl ℝ,rfl,rfl,fun _ _ => by simpa using hr,h⟩

lemma j1_reverse (h : J1Near f g r) : J1Near g f r := by
  obtain ⟨e,h₀,h₁,he,hh⟩ := h
  have h₀' : e.symm 0 = 0 := by rw [e.symm_apply_eq]; exact h₀.symm
  have h₁' : e.symm 1 = 1 := by rw [e.symm_apply_eq]; exact h₁.symm
  refine ⟨e.symm,h₀',h₁',?_,?_⟩
  · intro t ht
    simpa [abs_sub_comm] using he (e.symm t) (iso_mem h₀' h₁' ht)
  · intro t ht
    simpa [abs_sub_comm] using hh (e.symm t) (iso_mem h₀' h₁' ht)

lemma j1_increase (h : J1Near f g r) (hrs : r ≤ s) : J1Near f g s := by
  obtain ⟨e,h₀,h₁,he,hh⟩ := h
  exact ⟨e,h₀,h₁,he.mono hrs,hh.mono hrs⟩

def jRadii (f g : Trajectory) := {r : ℝ | 0 < r ∧ (1 ≤ r ∨ J1Near f g r)}

def jDist (f g : Trajectory) := sInf (jRadii f g)

lemma jRadii_nonempty (f g : Trajectory) : (jRadii f g).Nonempty :=
  ⟨1,one_pos,Or.inl le_rfl⟩

lemma jRadii_bdd (f g : Trajectory) : BddBelow (jRadii f g) :=
  ⟨0,fun _ h => h.1.le⟩

lemma jDist_nonneg (f g : Trajectory) : 0 ≤ jDist f g :=
  le_csInf (jRadii_nonempty ..) fun _ h => h.1.le

lemma jDist_le_one (f g : Trajectory) : jDist f g ≤ 1 :=
  csInf_le (jRadii_bdd ..) ⟨one_pos,Or.inl le_rfl⟩

lemma jDist_le (hr : 0 < r) (h : J1Near f g r) : jDist f g ≤ r :=
  csInf_le (jRadii_bdd ..) ⟨hr,Or.inr h⟩

lemma j1_of_dist (hr : r ≤ 1) (h : jDist f g < r) : J1Near f g r := by
  obtain ⟨s,⟨_,hs|hs⟩,h'⟩ := (csInf_lt_iff (jRadii_bdd ..) (jRadii_nonempty ..)).mp h
  · exact (not_le_of_gt h' (hr.trans hs)).elim
  · exact j1_increase hs h'.le

lemma jDist_self (f : Trajectory) : jDist f f = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add ?_) (jDist_nonneg ..)
  intro ε hε
  rw [zero_add]
  exact jDist_le hε (j1_of_near hε (fun _ _ => by simpa using hε))

lemma jDist_symm (f g : Trajectory) : jDist f g = jDist g f := by
  unfold jDist
  congr 1
  ext x
  exact and_congr_right fun _ => or_congr_right' fun _ => ⟨j1_reverse,j1_reverse⟩

lemma jDist_triangle (f g u : Trajectory) : jDist f u ≤ jDist f g + jDist g u := by
  have h₀ := jDist_le_one f u
  rw [← sub_le_iff_le_add]
  apply le_csInf (jRadii_nonempty ..)
  intro r hr
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply le_csInf (jRadii_nonempty ..)
  intro s hs
  rw [sub_le_iff_le_add,add_comm]
  obtain ⟨h₁,h₂|h₂⟩ := hr
  · linarith [hs.1]
  obtain ⟨h₃,h₄|h₄⟩ := hs
  · linarith
  exact jDist_le (add_pos h₁ h₃) (h₂.trans h₄)

lemma jDist_zero (hf : CadlagOnUnit f) (hg : CadlagOnUnit g)
    (h : jDist f g = 0) : Set.EqOn f g Grid.interval := by
  intro t ht
  by_contra hne
  let r := |f t-g t|/3
  have hp : 0 < r := by unfold r; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  rcases lt_or_eq_of_le ht.2 with ht'|ht'
  · obtain ⟨a,ha,h₁⟩ := Metric.continuousWithinAt_iff.mp (hf.1 t ⟨ht.1,ht'⟩) r hp
    obtain ⟨b,hb,h₂⟩ := Metric.continuousWithinAt_iff.mp (hg.1 t ⟨ht.1,ht'⟩) r hp
    let δ := min (min r 1) (min (a/2) (min b (1-t))) / 2
    have hd : 0 < δ := half_pos (lt_min (lt_min hp one_pos)
      (lt_min (half_pos ha) (lt_min hb (sub_pos.mpr ht'))))
    obtain ⟨⟨hdr,hd1⟩,hda,hdb,hdt⟩ :
        (δ < r ∧ δ < 1) ∧ δ < a/2 ∧ δ < b ∧ δ < 1-t := by
      simp only [← lt_min_iff]
      exact half_lt_self (by unfold δ at hd; linarith)
    obtain ⟨e,_,_,he,h₃⟩ := j1_of_dist hd1.le (h ▸ hd : jDist f g < δ)
    have hs : t+δ ∈ Grid.interval := ⟨by linarith [ht.1],by linarith⟩
    have hv : |e (t+δ) - (t+δ)| < δ := he _ hs
    rw [abs_lt] at hv
    have hu := h₁ (x := e (t+δ)) (show t ≤ e (t+δ) by linarith)
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have hw := h₂ (x := t+δ) (show t ≤ t+δ by linarith)
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have h₄ : |f (e (t+δ)) - g (t+δ)| < r := (h₃ _ hs).trans hdr
    rw [Real.dist_eq,abs_lt] at hu hw
    rw [abs_lt] at h₄
    have hz : |f t-g t| < 3*r := by rw [abs_lt]; constructor <;> linarith
    unfold r at hz
    linarith
  · subst t
    obtain ⟨e,_,he,_,h₁⟩ := j1_of_dist (min_le_right r 1)
      (show jDist f g < min r 1 by rw [h]; exact lt_min hp one_pos)
    have h₂ : |f (e 1)-g 1| < r := (h₁ 1 ht).trans_le (min_le_left _ _)
    rw [he] at h₂
    unfold r at *
    linarith


end
end FirstBatch.IV.Poisson
