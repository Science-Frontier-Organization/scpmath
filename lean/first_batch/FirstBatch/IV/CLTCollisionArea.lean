import FirstBatch.IV.CLTCollisionCells

/-! # IV (5.28) and (C.8). Areas of all short rectangles meeting a cell -/

namespace FirstBatch.IV.Poisson.Collision
open MeasureTheory ProbabilityTheory Finset ClockGrid Discrepancy
open scoped Classical ENNReal NNReal
noncomputable section

def band (b i : ℕ) (R : ℝ) : Set ℝ :=
  Set.Ico (clock b i - R) (clock b i + R + width b 0)

def coeff (b : ℕ) := 4 * Real.sqrt b * (2 + width b 0)

lemma coeff_nonneg (b : ℕ) : 0 ≤ coeff b :=
  mul_nonneg (by positivity) (add_nonneg (by norm_num) (width_nonneg ..))

variable {b n i j : ℕ} {R x : ℝ} {U : Set Plane}

lemma in_band (hb : 0 < b) (h : |clock b i - clock b j| ≤ R) (hx : x ∈ tile b j) :
    x ∈ band b i R := by
  have hw := width_antitone hb (Nat.zero_le j)
  have h' := abs_le.mp h
  unfold width at hw
  exact ⟨by linarith [hx.1],by unfold width; linarith [hx.2]⟩

lemma in_union (hb : 0 < b) (R : ℝ) (i : Cell n) :
    incident b R i ⊆
    (tile b i ×ˢ band b i R) ∪ (band b i R ×ˢ tile b i) := by
  intro p hp
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
  have h := (link_spec hj).2.1
  rcases link_cases hj with ⟨_,a,c⟩|⟨_,a,c⟩
  · exact Or.inl ⟨a,in_band hb h c⟩
  · exact Or.inr ⟨in_band hb h a,c⟩

lemma area (hb : 0 < b) (hR : 0 ≤ R) {i : Cell n} (h : U ⊆ incident b R i) :
    volume.real U ≤ 2 * width b i * (2*R + width b 0) := by
  have hu := h.trans (in_union hb R i)
  have hf : volume ((tile b i ×ˢ band b i R) ∪ (band b i R ×ˢ tile b i)) < ⊤ := by
    rw [Measure.volume_eq_prod]
    apply measure_union_lt_top <;> rw [Measure.prod_prod] <;> unfold tile band <;>
      rw [Real.volume_Ico,Real.volume_Ico] <;> finiteness
  have ht : volume.real (tile b i) = width b i := by
    rw [tile,Real.volume_real_Ico]
    exact max_eq_left (width_nonneg b i)
  have hw : volume.real (band b i R) = 2*R + width b 0 := by
    rw [band,Real.volume_real_Ico]
    have ha := width_nonneg b 0
    rw [max_eq_left (by linarith)]
    ring
  refine (measureReal_mono hu hf.ne).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [Measure.volume_eq_prod,measureReal_prod_prod,measureReal_prod_prod,ht,hw]
  ring

lemma width_bound (hb : 0 < b) (i : ℕ) :
    width b i * Real.sqrt ((i:ℝ)+1) ≤ 2 * Real.sqrt b := by
  have h := width_product b i
  have hh : width b i * clock b (i+1) ≤ 4 * (b:ℝ) := by
    rw [← h]
    apply mul_le_mul_of_nonneg_left _ (width_nonneg ..)
    exact le_add_of_nonneg_right (clock_nonneg ..)
  rw [clock,Nat.cast_add,Nat.cast_one] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * Real.sqrt b by positivity)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg b)]

/-- The estimate includes the large initial cell i = 0. -/
lemma area_bound (hb : 0 < b) (hR : 0 ≤ R) {i : Cell n} (h : U ⊆ incident b R i) :
    volume.real U ≤ coeff b * (R+1) / Real.sqrt ((i.val:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity)]
  have h₀ := width_nonneg b 0
  calc
    _ ≤ 2 * width b i * (2*R + width b 0) * Real.sqrt ((i.val:ℝ)+1) :=
      mul_le_mul_of_nonneg_right (area hb hR h) (by positivity)
    _ = 2 * (width b i * Real.sqrt ((i.val:ℝ)+1)) * (2*R + width b 0) := by ring
    _ ≤ 2 * (2 * Real.sqrt b) * ((2 + width b 0)*(R+1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (width_bound hb _) (by norm_num))
        (by nlinarith) (by positivity) (by positivity)
    _ = _ := by unfold coeff; ring

def w (b n i : ℕ) := coeff b * (scale n)^2 / Real.sqrt ((i:ℝ)+1)

lemma w_nonneg (b n i : ℕ) : 0 ≤ w b n i :=
  div_nonneg (mul_nonneg (coeff_nonneg _) (sq_nonneg _)) (by positivity)

lemma w_upper (b n i : ℕ) : w b n i ≤ coeff b * (scale n)^2 :=
  div_le_self (mul_nonneg (coeff_nonneg _) (sq_nonneg _))
    (by rw [Real.one_le_sqrt]; simp)

lemma area_le_w (hb : 0 < b) {i : Cell n} (h : U ⊆ incident b (Discrepancy.cutoff n) i) :
    volume.real U ≤ w b n i := by
  refine (area_bound hb (show 0 ≤ Discrepancy.cutoff n from sq_nonneg _) h).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (coeff_nonneg _)
  unfold Discrepancy.cutoff scale
  nlinarith [Real.log_nonneg (show 1 ≤ (n:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])]

lemma harmonic (n : ℕ) : (∑ i : Cell n, 1/((i.val:ℝ)+1)) ≤ scale n := by
  have he : Icc 1 (n+1) = Ico 1 (n+2) := by ext; simp; omega
  have h := sum_recip_le (n+1)
  rw [he,Finset.sum_Ico_eq_sum_range] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => 1/((i:ℝ)+1)) (n+1)]
  simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ),
    add_assoc,one_add_one_eq_two,scale] using h

lemma square_sum (b n : ℕ) :
    (∑ i : Cell n, w b n i ^ 2) ≤ coeff b ^ 2 * scale n ^ 5 := by
  calc
    _ = (coeff b * scale n ^ 2)^2 * ∑ i : Cell n, 1/((i.val:ℝ)+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [w,div_pow,Real.sq_sqrt (by positivity),mul_one_div]
    _ ≤ (coeff b * scale n ^ 2)^2 * scale n :=
      mul_le_mul_of_nonneg_left (harmonic n) (sq_nonneg _)
    _ = _ := by ring

end
end FirstBatch.IV.Poisson.Collision
