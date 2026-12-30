import FirstBatch.IV.Gap
import FirstBatch.IV.Tilt

/-! # Strict rate inequalities, uniformly over meshes

We use no hypothesis about the signs or nondegeneracy of limiting
coefficients. Positive influence on a strip of linear variance mass
gives a lower variance bound by projection and an upper growth bound
by a small entropy tilt.
-/

open Filter Topology Finset

namespace FirstBatch.IV.Grid
noncomputable section

variable {M n : ℕ}

/-- A single strictly positive constant independent of the mesh. -/
def margin : ℝ := gain^2 * Real.exp (-2) / 8

lemma margin_pos : 0 < margin := by
  have := gain_pos
  unfold margin
  positivity

lemma variance_strip (hM : 0 < M) (n : ℕ) :
    gain^2 * (∑ i ∈ strip M n, bitVar (base M) i) ≤ variance M n :=
  var_lower (base M) (strip_subset M n) F gain_pos.le
    (fun _ hi => influence_short (base_regular hM) hi)

lemma mean_strip (hM : 0 < M) (n : ℕ) :
    mean M n + (gain^2/4) * (∑ i ∈ strip M n, bitVar (base M) i) ≤ n := by
  have hε : gain/2 ∈ Set.Ico (0:ℝ) 1 := ⟨by linarith [gain_pos],by linarith [gain_lt_one]⟩
  have he : (law M n).avg (fun S => Real.exp (F S)) ≤ Real.exp n := by
    simp only [exp_F]
    exact annealed_le hM n
  rw [show gain^2/4 = (gain/2)*gain - (gain/2)^2 by ring]
  apply mean_log_loss (base_interior hM) (strip_subset M n) hε F n he
  intro q hq i hi
  have hr : Regular M q := by
    refine ⟨hM,fun j => (hq j).1, fun j => (hq j).2.trans ?_⟩
    rw [show 2/(M:ℝ)^2 = 2*(1/(M:ℝ)^2) by ring]
    exact mul_le_mul_of_nonneg_left (occupiedProb_le (by positivity)) (by norm_num)
  exact influence_short hr hi

lemma strip_double (hM : 0 < M) (hn : 0 < n) :
    (n:ℝ) * Real.exp (-2) ≤ ∑ i ∈ strip M (n*2), bitVar (base M) i := by
  have h := strip_variance hM (n*2-1)
  rw [show n*2-1+1 = n*2 by omega] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show n ≤ n*2-1 by omega)) (Real.exp_pos _).le) h

lemma variance_double (hM : 0 < M) (hn : 0 < n) :
    2 * margin * n ≤ variance M (n*2) := by
  refine le_trans ?_ (variance_strip hM _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (strip_double hM hn) (sq_nonneg gain))
  have h : 0 ≤ margin * n := mul_nonneg margin_pos.le (by positivity)
  unfold margin at *
  linarith

lemma mean_double (hM : 0 < M) (hn : 0 < n) :
    mean M (n*2) ≤ 2 * (1-margin) * n := by
  have h := mean_strip hM (n*2)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  have h₁ := mul_le_mul_of_nonneg_left (strip_double hM hn)
    (by positivity : 0 ≤ gain^2/4)
  unfold margin
  linarith

variable {μ₀ v₀ : ℝ}

lemma Rates.var_lower (h : Rates M μ₀ v₀) (hM : 0 < M) : margin ≤ v₀ := by
  have h₁ : 2*margin ≤ v₀ * ↑(2:ℕ) := by
    apply ge_of_tendsto (h.varLimit 2) ∘ Eventually.of_forall
    intro k
    rw [dilate,le_div_iff₀ (by positivity)]
    simpa using variance_double (n := 2^k) hM (by positivity)
  norm_num at h₁
  linarith

lemma Rates.mean_upper (h : Rates M μ₀ v₀) (hM : 0 < M) : μ₀ ≤ 1-margin := by
  have h₁ : μ₀ * ↑(2:ℕ) ≤ 2*(1-margin) := by
    apply le_of_tendsto (h.meanLimit 2) ∘ Eventually.of_forall
    intro k
    rw [dilate,div_le_iff₀ (by positivity)]
    simpa using mean_double (n := 2^k) hM (by positivity)
  norm_num at h₁
  linarith

/-- Lemma 3.3 in the finite mesh model. The quantitative inequalities
`mean_lower`, `mean_upper`, `var_lower` are uniform in `M`. -/
theorem Rates.strict (h : Rates M μ₀ v₀) (hM : 0 < M) :
    0 < μ₀ ∧ μ₀ < 1 ∧ 0 < v₀ := by
  refine ⟨?_,by linarith [h.mean_upper hM,margin_pos],margin_pos.trans_le (h.var_lower hM)⟩
  exact (div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) (by norm_num)).trans_le
    (h.mean_lower hM)

end
end FirstBatch.IV.Grid
