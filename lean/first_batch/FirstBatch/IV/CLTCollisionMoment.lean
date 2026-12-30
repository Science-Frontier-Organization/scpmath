import FirstBatch.IV.CLTCollisionArea
import FirstBatch.IV.CLTCollisionCount

/-! # Moment bounds for the retained pair-cell incidences of any single colouring -/

namespace FirstBatch.IV.Poisson.Collision
open MeasureTheory ProbabilityTheory Finset ClockGrid Discrepancy
open scoped Classical ENNReal NNReal
noncomputable section
open PPP

def singleConst (b k : ℕ) := collisionConst k * (1+coeff b)^(2*k-2) * coeff b ^ 2

lemma single_nonneg (b k : ℕ) : 0 ≤ singleConst b k :=
  mul_nonneg (mul_nonneg (collisionConst_nonneg _) (pow_nonneg
    (add_nonneg zero_le_one (coeff_nonneg _)) _)) (sq_nonneg _)

def colourConst (b k : ℕ) := positiveConst k * ((singleConst b 1)^k + singleConst b k)

lemma colour_nonneg (b k : ℕ) : 0 ≤ colourConst b k :=
  mul_nonneg (positiveConst_nonneg _) (add_nonneg
    (pow_nonneg (single_nonneg ..) _) (single_nonneg ..))

variable {b n k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Cloud}

lemma sum_budget (b n : ℕ) (hk : 0 < k) :
    (∑ i : Cell n, collisionConst k * w b n i ^ 2 * (1+w b n i)^(2*k-2)) ≤
      singleConst b k * (scale n ^ 5)^k := by
  let M := coeff b
  let d := 2*k-2
  have hm : 0 ≤ M := coeff_nonneg _
  have hs := scale_one n
  have hu (i : Cell n) : 1 + w b n i ≤ (1+M)*(scale n)^2 := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hs) (w_upper ..)
  have hc := collisionConst_nonneg k
  calc
    _ ≤ (collisionConst k * ((1+M)*scale n^2)^d) * ∑ i : Cell n, w b n i ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_right_comm (collisionConst k) _ (w b n i ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (w_nonneg ..)) (hu i) d) (by positivity)
    _ ≤ (collisionConst k * ((1+M)*scale n^2)^d) * (M^2 * scale n ^ 5) :=
      mul_le_mul_of_nonneg_left (square_sum b n) (by positivity)
    _ = singleConst b k * scale n ^ (2*d+5) := by
      rw [mul_pow,pow_add,pow_mul]
      change _ = (collisionConst k * (1+M)^d * M^2) * _
      ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by unfold d; omega)) (single_nonneg ..)

lemma degree_mean (h : Process P A volume) (hb : 0 < b) (R : ℝ) (hR : 0 ≤ R)
    (i : Cell n) :
    (∫ ω, (countIn (incident b R i) (A (horizon b n) ω):ℝ) ∂P) ≤
      coeff b * (R+1) / Real.sqrt ((i.val:ℝ)+1) := by
  rw [(h.count_mean intensity_volume (incident_measurable ..) (incident_triangle ..)).2]
  exact area_bound hb hR (Set.Subset.refl _)

def byCell (A : ℕ → Ω → Cloud) (b : ℕ) (S : Finset (Cell n)) (i : Cell n) (ω : Ω) :=
  twice (countIn (packet b (Discrepancy.cutoff n) S i) (A (horizon b n) ω))

lemma byCell_moment (h : Process P A volume) (hb : 0 < b) (hk : 0 < k)
    (S : Finset (Cell n)) (i : Cell n) :
    Integrable (fun ω => byCell A b S i ω ^ k) P ∧
    (∫ ω, byCell A b S i ω ^ k ∂P) ≤
      collisionConst k * w b n i ^ 2 * (1+w b n i)^(2*k-2) := by
  have ht := packet_triangle b (Discrepancy.cutoff n) S i
  have hm := packet_measurable b (Discrepancy.cutoff n) S i
  exact poisson_collision_bound (h.count_measurable hm ht) (h.count_law intensity_volume hm ht)
    (by rw [ENNReal.coe_toNNReal_eq_toReal]; exact area_le_w hb (packet_subset ..)) hk

lemma byCell_sum (h : Process P A volume) (hb : 0 < b) (hk : 0 < k)
    (S : Finset (Cell n)) :
    (∑ i, ∫ ω, byCell A b S i ω ^ k ∂P) ≤ singleConst b k * (scale n ^ 5)^k :=
  (sum_le_sum fun i _ => (byCell_moment h hb hk S i).2).trans (sum_budget b n hk)

lemma byCell_independent (h : Process P A volume) (b : ℕ) (S : Finset (Cell n)) :
    iIndepFun (byCell A b S) P := by
  have hi := h.counts_independent intensity_volume
    (packet_measurable b (Discrepancy.cutoff n) S)
    (packet_triangle b (Discrepancy.cutoff n) S) (packet_disjoint b (Discrepancy.cutoff n) S)
  exact hi.comp (fun _ => twice) (fun _ => measurable_of_countable _)

theorem single_colour (h : Process P A volume) (hb : 0 < b) (hk : 0 < k)
    (S : Finset (Cell n)) :
    Integrable (fun ω => coloured b (Discrepancy.cutoff n) S (A (horizon b n) ω) ^ k) P ∧
    (∫ ω, coloured b (Discrepancy.cutoff n) S (A (horizon b n) ω) ^ k ∂P) ≤
      colourConst b k * (scale n ^ 5)^k := by
  have hm (i) : Measurable (byCell A b S i) := (measurable_of_countable twice).comp
    (h.count_measurable (packet_measurable b (Discrepancy.cutoff n) S i) (packet_triangle ..))
  have hn (i ω) : 0 ≤ byCell A b S i ω := twice_nonneg _
  obtain ⟨hi,he⟩ := positive_sum_bound univ hm hn (byCell_independent h b S) hk
    (fun i _ => (byCell_moment h hb hk S i).1)
  refine ⟨hi,he.trans ?_⟩
  have h₁ := byCell_sum h hb (by decide : 0 < 1) S
  simp only [pow_one] at h₁
  rw [colourConst,mul_assoc,add_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (sum_nonneg fun i _ => integral_nonneg (hn i)) h₁ k)
    (byCell_sum h hb hk S)) (positiveConst_nonneg _)

end
end FirstBatch.IV.Poisson.Collision
