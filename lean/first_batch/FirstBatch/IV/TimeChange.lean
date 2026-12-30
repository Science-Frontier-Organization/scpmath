import FirstBatch.IV.PathLaw
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Deterministic time changes and passage laws

The input path for the main transfer has the exact normalization (1.4).
The factor √2 and the clock s/2 in (7.12) are obtained by taking
n = ⌈4a²⌉, with no interpolation or rounding assumption on the input.
-/

open MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV
noncomputable section

lemma time_change_local {ι : Type*} {l : Filter ι}
    {T : Set ℝ} {g : Trajectory} {g' : ι → Trajectory} {k : ι → ℝ} {c : ℝ}
    {B : Trajectory} (hB : ContinuousOn B (Set.Icc 0 1))
    (hk : Tendsto k l (𝓝 c)) (hg : TendstoUniformlyOn g' g l T)
    (hS : Set.MapsTo g T (Set.Icc 0 1))
    (hS' : ∀ᶠ i in l, Set.MapsTo (g' i) T (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ W : Trajectory, NearOn (Set.Icc 0 1) W B δ →
      NearOn T (fun t => k i * W (g' i t)) (fun t => c * B (g t)) ε := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  simp only [Real.norm_eq_abs] at hM
  have hM₀ := (abs_nonneg _).trans (hM 0 (by simp))
  let δ := ε / (4*(|c|+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨η,hη,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hB) δ hd
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hS', uniform_iff_near.mp hg η hη,
    Metric.tendsto_nhds.mp hk 1 zero_lt_one,
    Metric.tendsto_nhds.mp hk (ε / (2*(M+1))) (by positivity)] with i hi h₁ h₂ h₃ W hw t ht
  rw [Real.dist_eq] at h₂ h₃
  have h₄ : |k i| ≤ |c| + 1 := by linarith [abs_sub_abs_le_abs_sub (k i) c]
  have h₅ : |B (g' i t) - B (g t)| < δ := by
    simpa [Real.dist_eq] using hf _ (hi ht) _ (hS ht)
      (show dist (g' i t) (g t) < η by rw [Real.dist_eq]; exact h₁ t ht)
  have hv : |W (g' i t) - B (g t)| < δ + δ :=
    (abs_sub_le _ (B (g' i t)) _).trans_lt (add_lt_add (hw _ (hi ht)) h₅)
  have hx : |k i| * |W (g' i t) - B (g t)| < ε/2 := by
    apply (mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)).trans_lt
    have he : (|c|+1) * (δ+δ) = ε/2 := by
      unfold δ
      field_simp
      ring
    exact (mul_lt_mul_of_pos_left hv (by positivity : 0 < |c|+1)).trans_eq he
  have hy : |k i - c| * |B (g t)| < ε/2 := by
    apply (mul_le_mul_of_nonneg_left ((hM _ (hS ht)).trans
      (by linarith : M ≤ M+1)) (abs_nonneg _)).trans_lt
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*(M+1))).mp h₃]
  rw [show k i * W (g' i t) - c * B (g t) =
    k i * (W (g' i t) - B (g t)) + (k i - c) * B (g t) by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  linarith

def fourthRoot (x : ℝ) := Real.sqrt (Real.sqrt x)

lemma fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x := by
  unfold fourthRoot
  positivity

lemma fourthRoot_tendsto : Tendsto fourthRoot atTop atTop :=
  sqrt_tends_infty.comp sqrt_tends_infty

def mainPath {b : ℕ} (U : History b) (μ σ : ℝ) (n : ℕ) (t : ℝ) :=
  (L U ⌊n*t⌋₊ - μ * Real.sqrt (n*t)) / (σ * fourthRoot n)

def scaleN (a : ℝ) := ⌈4*a^2⌉₊
def scaleClock (a s : ℝ) := a^2 * s^2 / (scaleN a : ℝ)
def scaleFactor (a : ℝ) := fourthRoot (scaleN a) / Real.sqrt a

lemma square_atTop : Tendsto (fun a : ℝ => a^2) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
  change a ≤ a^2
  nlinarith

lemma scaleN_tends : Tendsto scaleN atTop atTop :=
  tendsto_nat_ceil_atTop.comp (square_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))

lemma scaleN_pos {a : ℝ} (ha : 0 < a) : 0 < (scaleN a:ℝ) :=
  lt_of_lt_of_le (by positivity : 0 < 4*a^2) (Nat.le_ceil _)

lemma scaleN_ratio : Tendsto (fun a : ℝ => (scaleN a:ℝ) / a^2) atTop (𝓝 4) :=
  (tendsto_nat_ceil_mul_div_atTop (by norm_num : (0:ℝ) ≤ 4)).comp square_atTop

lemma scaleFactor_tends : Tendsto scaleFactor atTop (𝓝 (Real.sqrt 2)) := by
  have h := scaleN_ratio.sqrt.sqrt
  rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [scaleFactor, fourthRoot, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le,
    Real.sqrt_div (by positivity)]

lemma scaleClock_maps {a : ℝ} (ha : 0 < a) :
    Set.MapsTo (scaleClock a) (Set.Icc 0 2) (Set.Icc 0 1) := by
  intro s hs
  unfold scaleClock
  refine ⟨by positivity, (div_le_one (scaleN_pos ha)).mpr ?_⟩
  have hs' : s^2 ≤ 4 := by nlinarith [hs.1,hs.2]
  apply le_trans _ (Nat.le_ceil _)
  nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg a)]

lemma scaleClock_limit :
    TendstoUniformlyOn scaleClock (fun s => s^2 / 4) atTop (Set.Icc 0 2) := by
  have h : Tendsto (fun a => a^2 / (scaleN a:ℝ)) atTop (𝓝 (1/4)) := by
    simpa [one_div] using scaleN_ratio.inv₀ (by norm_num)
  apply uniform_iff_near.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h (ε/4) (by positivity)] with a ha s hs
  rw [Real.dist_eq] at ha
  unfold scaleClock
  rw [show a^2 * s^2 / (scaleN a:ℝ) - s^2 / 4 =
    s^2 * (a^2/(scaleN a:ℝ) - 1/4) by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hs' : s^2 ≤ 4 := by nlinarith [hs.1,hs.2]
  exact (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)).trans_lt (by linarith)

lemma scaleClock_limit_maps :
    Set.MapsTo (fun s : ℝ => s^2/4) (Set.Icc 0 2) (Set.Icc 0 1) := by
  intro s hs
  exact ⟨by positivity, by nlinarith [hs.1,hs.2]⟩

variable {b : ℕ} {μ σ : ℝ}

lemma forward_mainPath (U : History b) {a s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) :
    forward U μ σ a s = scaleFactor a * mainPath U μ σ (scaleN a) (scaleClock a s) := by
  have hn := scaleN_pos ha
  have hf := fourthRoot_pos hn
  have he : (scaleN a : ℝ) * scaleClock a s = a^2 * s^2 := by
    rw [scaleClock]
    field_simp
  rw [mainPath, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le, Real.sqrt_sq hs,
    forward, scaleFactor, ← mul_assoc μ]
  rw [div_mul_div_comm, mul_comm (fourthRoot _), mul_comm σ,
    ← mul_assoc (Real.sqrt a) σ, mul_div_mul_right _ _ hf.ne']

def sqrtLimit (B : Trajectory) (t : ℝ) := B (Real.sqrt t)
def doubleLimit (B : Trajectory) (s : ℝ) := Real.sqrt 2 * B (s/2)

lemma sqrtLimit_continuous {B : Trajectory} (hB : ContinuousOn B (Set.Icc 0 1)) :
    ContinuousOn (sqrtLimit B) (Set.Icc 0 1) := by
  apply hB.comp Real.continuous_sqrt.continuousOn
  intro t ht
  exact ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt ht.2⟩

lemma doubleLimit_continuous {B : Trajectory} (hB : ContinuousOn B (Set.Icc 0 1)) :
    ContinuousOn (doubleLimit B) (Set.Icc 0 2) := by
  apply continuousOn_const.mul
  apply hB.comp (continuousOn_id.div_const _)
  intro t ht
  exact ⟨by change 0 ≤ t/2; linarith [ht.1], by change t/2 ≤ 1; linarith [ht.2]⟩

variable {Γ Ω : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {P : Measure Γ} {Q : Measure Ω} {B : Ω → Trajectory} {U : Γ → History b}

/-- Time change (7.10)–(7.12). This does not evaluate a step function at
an input converging to a fixed point without controlling the whole path. -/
theorem mainPath_to_forward (hc : ∀ᵐ ω ∂Q, ContinuousOn (B ω) (Set.Icc 0 1))
    (h : PathLimit (Ω := fun _ : ℕ => Γ) (Set.Icc 0 1) atTop (fun _ => P)
      (fun n ω => mainPath (U ω) μ σ n) Q (fun ω => sqrtLimit (B ω))) :
    PathLimit (Ω := fun _ : ℝ => Γ) (Set.Icc 0 2) atTop (fun _ => P)
      (fun a ω => forward (U ω) μ σ a) Q (fun ω => doubleLimit (B ω)) := by
  apply (h.reindex scaleN_tends).transfer_all
  filter_upwards [hc] with ω hω ε hε
  obtain ⟨δ,hd,hl⟩ := time_change_local (sqrtLimit_continuous hω)
    scaleFactor_tends scaleClock_limit scaleClock_limit_maps
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ha => scaleClock_maps ha) hε
  refine ⟨δ,hd,?_⟩
  filter_upwards [hl,eventually_gt_atTop 0] with a ha ha' w hw s hs
  have hm := ha _ hw s hs
  rw [forward_mainPath _ ha' hs.1, doubleLimit]
  have he : Real.sqrt (s^2/4) = s/2 := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hs.1, show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simpa only [sqrtLimit,he] using hm

/-- Functional passage law (7.21) derived from the logarithmic process law.
For Brownian B, `doubleLimit B` has the Brownian normalization on [0,2]. -/
theorem mainPath_to_passage (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hc : ∀ᵐ ω ∂Q, ContinuousOn (B ω) (Set.Icc 0 1))
    (h : PathLimit (Ω := fun _ : ℕ => Γ) (Set.Icc 0 1) atTop (fun _ => P)
      (fun n ω => mainPath (U ω) μ σ n) Q (fun ω => sqrtLimit (B ω))) :
    PathLimit (Ω := fun _ : ℝ => Γ) (Set.Icc 0 1) atTop (fun _ => P)
      (fun a ω => arrival (U ω) hb μ σ a) Q
      (fun ω => inverseLimit (doubleLimit (B ω))) :=
  passage_path_limit hb hμ hσ (hc.mono fun _ hw => doubleLimit_continuous hw)
    (mainPath_to_forward hc h)

end
end FirstBatch.IV
