import FirstBatch.IV.WienerGrid

/-! # Joint characteristic functions of disjoint dyadic increments -/

namespace FirstBatch.IV.Wiener
open MeasureTheory Finset Real Filter Topology Grid
noncomputable section

def block (n : ℕ) (s t : ℝ) : Vec := point n t - point n s

lemma block_variance (n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    cov (block n s t) (block n s t) = down n t - down n s := by
  simp only [block,map_sub,LinearMap.sub_apply,
    point_cov_of_le _ (le_refl _),point_cov_of_le _ hst,point_cov_of_ge _ hst]
  ring

lemma block_cov_zero (n : ℕ) {s t u v : ℝ} (hs : s ≤ t) (hu : u ≤ v) (hd : t ≤ u) :
    cov (block n s t) (block n u v) = 0 := by
  simp only [block,map_sub,LinearMap.sub_apply,point_cov_of_le _ (hd.trans hu),
    point_cov_of_le _ hd,point_cov_of_le _ (hs.trans hd),point_cov_of_le _ (hs.trans (hd.trans hu))]
  ring

lemma block_wave (n : ℕ) {s t : ℝ} (hst : s ≤ t) (a : ℝ) :
    (∫ ω, wave ((stage n ω t - stage n ω s)*a) ∂law) =
      damp ((down n t - down n s)*a^2) := by
  have h := noise_fourier (a • block n s t)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,block_variance n hst] at h
  rw [show (down n t - down n s)*a^2 = a*(a*(down n t-down n s)) by ring]
  simpa only [block,map_sub,mul_comm a (noise _ _ - noise _ _),stage] using h

variable {ι : Type*} [Fintype ι]

lemma orthogonal_wave (x : ι → Vec) (v : ι → ℝ) (hdiag : ∀ i, cov (x i) (x i) = v i)
    (hoff : ∀ i j, i ≠ j → cov (x i) (x j) = 0) (w : ι → ℝ) :
    (∫ ω, wave (∑ i, noise ω (x i) * w i) ∂law) = damp (∑ i, v i * w i^2) := by
  classical
  let y := ∑ i, w i • x i
  have he (ω : Sample) : noise ω y = ∑ i, noise ω (x i) * w i := by
    simp only [y,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm ..
  have hx (i) : cov (x i) y = w i * v i := by
    unfold y
    rw [map_sum,Finset.sum_eq_single i]
    · simp [hdiag]
    · intro j _ hj
      rw [map_smul,hoff _ _ hj.symm,smul_zero]
    · simp
  have hy : cov y y = ∑ i, v i * w i^2 := by
    change cov (∑ i, w i • x i) y = _
    rw [map_sum cov,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,hx]
    ring
  simp_rw [← he,noise_fourier,hy]

lemma blocks_wave (n : ℕ) (u v : ι → ℝ) (hu : ∀ i, u i ≤ v i)
    (hd : ∀ i j, i ≠ j → v i ≤ u j ∨ v j ≤ u i) (w : ι → ℝ) :
    (∫ ω, wave (∑ i, (stage n ω (v i) - stage n ω (u i))*w i) ∂law) =
      damp (∑ i, (down n (v i) - down n (u i))*w i^2) := by
  let x := fun i => block n (u i) (v i)
  have h (i j) (hij : i ≠ j) : cov (x i) (x j) = 0 := by
    rcases hd i j hij with ht|ht
    · exact block_cov_zero n (hu i) (hu j) ht
    · rw [cov_symm]
      exact block_cov_zero n (hu j) (hu i) ht
  simpa only [x,block,map_sub,stage] using
    orthogonal_wave x _ (fun i => block_variance n (hu i)) h w

end
end FirstBatch.IV.Wiener
