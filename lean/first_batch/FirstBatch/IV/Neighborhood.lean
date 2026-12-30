import FirstBatch.IV.Join

/-! # Uniform bounds on the intensity of incident short boxes -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid

variable {b n i j : ℕ} {R : ℝ}

def near (b n : ℕ) (R : ℝ) (i : ℕ) :=
  (range (horizon b n * mesh b n)).filter fun j =>
    index b n j ≤ n ∧ |clock b (index b n j) - clock b i| ≤ R

def radius (b : ℕ) (R : ℝ) := 2*R + width b 0 + 1

lemma radius_nonneg (b : ℕ) (hR : 0 ≤ R) : 0 ≤ radius b R :=
  add_nonneg (add_nonneg (by positivity) (width_nonneg _ _)) zero_le_one

lemma point_lower (hb : 0 < b) (n j : ℕ) :
    clock b (index b n j) ≤ (j:ℝ)/mesh b n := by
  have h := (code_ge hb (mesh_pos b n) (i := index b n j) (j := j)).mp le_rfl
  exact (mark_lower b (mesh_pos b n) _).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

lemma point_upper (hb : 0 < b) (hj : index b n j ≤ n) :
    ((j:ℝ)+1)/mesh b n ≤ clock b (index b n j) + width b 0 + 1 := by
  let i := index b n j
  have h₁ : j+1 ≤ mark b (mesh b n) (i+1) :=
    (code_lt hb (mesh_pos b n)).mp (Nat.lt_succ_self _)
  have h₂ : ((j:ℝ)+1)/mesh b n ≤ (mark b (mesh b n) (i+1):ℝ)/mesh b n :=
    div_le_div_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
  have h₃ : (↑(i+1:ℕ):ℝ)/mesh b n ≤ 1 := by
    rw [div_le_one (by exact_mod_cast mesh_pos b n)]
    exact_mod_cast (Nat.succ_le_succ hj).trans (mesh_length b n)
  refine h₂.trans ((mark_upper b (mesh_pos b n) (i+1)).trans ?_)
  have hm := width_antitone hb (Nat.zero_le i)
  rw [width] at hm
  change _ ≤ clock b i + width b 0 + 1
  linarith

lemma near_card (hb : 0 < b) (hR : 0 ≤ R) (n i : ℕ) :
    ((near b n R i).card:ℝ) / mesh b n ≤ radius b R := by
  let B := near b n R i
  by_cases h : B.Nonempty
  · let a := B.min' h
    let c := B.max' h
    have ha := (mem_filter.mp (show a ∈ near b n R i from min'_mem _ _)).2
    have hc := (mem_filter.mp (show c ∈ near b n R i from max'_mem _ _)).2
    have hbc : B ⊆ Icc a c := fun j hj => mem_Icc.mpr ⟨min'_le _ _ hj,le_max' _ _ hj⟩
    have hac : a ≤ c := min'_le _ _ (max'_mem _ _)
    have h₁ : (B.card:ℝ) ≤ (c:ℝ)+1-a := by
      have he := card_le_card hbc
      rw [Nat.card_Icc] at he
      have hs : B.card + a ≤ c+1 := by omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hs)
    refine (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (mesh b n:ℝ))).trans ?_
    rw [sub_div,radius]
    linarith [(abs_le.mp ha.2).1,(abs_le.mp hc.2).2,point_upper hb hc.1,point_lower hb n a]
  · rw [show near b n R i = ∅ from not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_div]
    exact radius_nonneg b hR

abbrev shortUniverse (b n : ℕ) (R : ℝ) := shortPart b n R (fineSet b n)

lemma short_in_range {e : Edge} (he : e ∈ shortUniverse b n R) :
    ends (index b n) e ⊆ range (n+1) := by
  have h := mem_short.mp (mem_filter.mp he).2
  unfold coarse at h
  simp only [ends,insert_subset_iff,singleton_subset_iff,mem_range]
  omega

lemma incident_near {e : Edge} (he : e ∈ shortUniverse b n R)
    (hi : i ∈ ends (index b n) e) :
    e.1 ∈ near b n R i ∧ e.2 ∈ near b n R i := by
  obtain ⟨he,he'⟩ := mem_filter.mp he
  obtain ⟨_,he₁,he₂⟩ := mem_window.mp he
  obtain ⟨h₁,h₂,h₃⟩ := mem_short.mp he'
  simp only [coarse] at h₁ h₂ h₃
  have h₄ := clock_mono b h₁.le
  simp only [near,mem_filter,mem_range,he₁.trans he₂,he₂,true_and,h₂,h₁.le.trans h₂]
  simp only [ends,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl <;> rw [abs_le,abs_le] <;> constructor <;> constructor <;> linarith

abbrev incident (b n : ℕ) (R : ℝ) :=
  intensity (ends (index b n)) (base (mesh b n)) (shortUniverse b n R)

lemma incident_le (hb : 0 < b) (hR : 0 ≤ R) (hi : i ∈ range (n+1)) :
    incident b n R i ≤ 2 * rounded b (mesh b n) i * radius b R := by
  let A := (shortUniverse b n R).filter (fun e => i ∈ ends (index b n) e)
  have he : incident b n R i = intensity (ends (index b n)) (base (mesh b n)) A i := by
    unfold incident intensity A
    simp [← sum_filter,filter_filter]
  have h₁ (e) (he : e ∈ A) := incident_near (mem_filter.mp he).1 (mem_filter.mp he).2
  rw [he]
  refine (incident_mass (index b n) h₁ (filter_subset _ _) (mesh b n) i).trans ?_
  rw [index,code_width hb (mesh_length b n) (Nat.le_of_lt_succ (mem_range.mp hi))]
  exact mul_le_mul_of_nonneg_left (near_card hb hR n i)
    (mul_nonneg (by norm_num) (rounded_nonneg _ _ _))

end
end FirstBatch.IV.ClockGrid
