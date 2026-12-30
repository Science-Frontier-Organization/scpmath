import FirstBatch.IV.WienerCovariance
import FirstBatch.IV.WienerPath

/-! # Existence of the Brownian limit process on [0,1]

The dyadic construction is on an explicit product of Gaussian coordinates.
Dominated convergence of bounded Fourier tests passes the finite-dimensional
laws to arbitrary disjoint real time intervals. -/

namespace FirstBatch.IV
open MeasureTheory ProbabilityTheory Finset Real Filter Topology
noncomputable section

namespace Wiener
open Grid

lemma wave_limit {f : ℕ → Sample → ℝ} {g : Sample → ℝ} {v : ℕ → ℝ} {a : ℝ}
    (mf : ∀ n, Measurable (f n))
    (hfg : ∀ ω, Good ω → Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hv : Tendsto v atTop (𝓝 a)) (he : ∀ n, (∫ ω, wave (f n ω) ∂law) = damp (v n)) :
    (∫ ω, wave (g ω) ∂law) = damp a := by
  have ht : Tendsto (fun n => ∫ ω, wave (f n ω) ∂law) atTop
      (𝓝 (∫ ω, wave (g ω) ∂law)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (wave_continuous.measurable.comp (mf n)).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact ae_of_all _ fun ω => (wave_norm _).le
    · filter_upwards [good_ae] with ω hω
      exact (wave_continuous.tendsto _).comp (hfg ω hω)
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht ((damp_continuous.tendsto _).comp hv)

lemma path_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    law.map (fun ω => path ω t - path ω s) = normal (t-s) := by
  apply normal_of_wave (sub_nonneg.mpr hst) ((measurable_path t).sub (measurable_path s))
  intro a
  refine wave_limit (f := fun n ω => (stage n ω t - stage n ω s)*a)
    (fun n => ((measurable_stage n t).sub (measurable_stage n s)).mul_const a) ?_
    (((down_tendsto (hs.trans hst)).sub (down_tendsto hs)).mul_const (a^2))
    (fun n => block_wave n hst a)
  intro ω hω
  exact ((stage_tendsto hω ⟨hs.trans hst,ht⟩).sub
    (stage_tendsto hω ⟨hs,hst.trans ht⟩)).mul_const a

lemma path_disjoint {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1)
    (hd : ∀ i j, i ≠ j → v i ≤ u j ∨ v j ≤ u i) :
    iIndepFun (fun i ω => path ω (v i) - path ω (u i)) law := by
  apply independent_of_wave (v := fun i => v i - u i) (fun i => sub_nonneg.mpr (hu i).2.1)
    (fun i => (measurable_path _).sub (measurable_path _))
    (fun i => path_increment (hu i).1 (hu i).2.1 (hu i).2.2)
  intro w
  refine wave_limit (f := fun n ω => ∑ i, (stage n ω (v i) - stage n ω (u i))*w i)
    (v := fun n => ∑ i, (down n (v i) - down n (u i))*w i^2)
    (fun n => by fun_prop) ?_ ?_ (fun n => blocks_wave n u v (fun i => (hu i).2.1) hd w)
  · intro ω hω
    refine tendsto_finset_sum _ fun i _ => ?_
    obtain ⟨ha,hb,hc⟩ := hu i
    exact ((stage_tendsto hω ⟨ha.trans hb,hc⟩).sub
      (stage_tendsto hω ⟨ha,hb.trans hc⟩)).mul_const _
  · refine tendsto_finset_sum _ fun i _ => ?_
    obtain ⟨ha,hb,_⟩ := hu i
    exact ((down_tendsto (ha.trans hb)).sub (down_tendsto ha)).mul_const _

theorem standard : StandardBrownian law path 1 where
  start := ae_of_all _ path_zero
  paths := good_ae.mono fun _ h => continuous_path h
  coord t _ := measurable_path t
  increments _ _ hs hst ht := path_increment hs hst ht
  independent _ u v hu hd := path_disjoint u v
    (fun i => ⟨(hu i).1,(hu i).2.1.le,(hu i).2.2⟩) hd

end Wiener

theorem brownian_exists :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (Q : Measure Ω) (B : Ω → Trajectory),
      IsProbabilityMeasure Q ∧ StandardBrownian Q B 1 :=
  ⟨Wiener.Sample,inferInstance,Wiener.law,Wiener.path,Wiener.law_prob,Wiener.standard⟩

end
end FirstBatch.IV
