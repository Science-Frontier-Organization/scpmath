import FirstBatch.IV.ContinuousRates

/-! # High centered moments on the full real half-line -/

open MeasureTheory Filter Topology
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {M n k : ℕ} {t μ v C : ℝ}

def unitCost (k : ℕ) : ℝ := 2^k * ((1+(k:ℝ))^k + (k:ℝ)^k * 129)

def powerCost (k : ℕ) (C : ℝ) : ℝ := 2^k * (2^k*(C*2^k+1122^k) + unitCost k)

lemma unitCost_nonneg (k : ℕ) : 0 ≤ unitCost k := by unfold unitCost; positivity

lemma powerCost_nonneg (k : ℕ) (hC : 0 ≤ C) : 0 ≤ powerCost k C := by
  have := unitCost_nonneg k
  unfold powerCost
  positivity

lemma Process.mean_mesh_gap (h : Process P A volume) (g : Grid.Absolute μ v)
    (hM : 0 < M) (hf : (n+1)^3 ≤ M) (ht : 1 ≤ t)
    (hn : (n:ℝ) ≤ t) (hn' : t ≤ (n:ℝ)+1) :
    |m P A t - Grid.mean M (n+1)| ≤ 1122 := by
  have h₁ := h.mean_estimate g (zero_le_one.trans ht)
  have h₂ := g.meanApprox _ _ hM hf
  rw [Nat.cast_succ] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> nlinarith [g.strict.1,g.strict.2.1]

lemma part_moment (hM : 0 < M) (ht : 1 ≤ t) (hn : (n:ℝ) ≤ t)
    {a : ℝ} (ha : |a - Grid.mean M (n+1)| ≤ 1122)
    (hC : 0 ≤ C) (hg : Grid.Growth k C) :
    (Grid.law M (n+1)).avg (fun S => |part M t S-a|^k) ≤
      powerCost k C * (Real.sqrt t)^k := by
  have ht' := Real.one_le_sqrt.mpr ht
  have hp := Real.sqrt_nonneg t
  have hs : Real.sqrt ((n+1:ℕ):ℝ) ≤ 2*Real.sqrt t := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ t),Nat.cast_succ]
    exact ⟨by positivity,by linarith⟩
  have hm := FiniteLaw.avg_abs_pow_sub (Grid.law M (n+1)) (Grid.fluct M (n+1))
    (hg M hM _ (Nat.succ_pos n)) (a - Grid.mean M (n+1))
  simp only [Grid.fluct,sub_sub_sub_cancel_right] at hm
  have he (S : Grid.Config) (_ : S ∈ (Grid.law M (n+1)).atoms) :
      |part M t S - a|^k ≤ (2:ℝ)^k *
        (|Grid.F S-a|^k + |Grid.F S - Grid.pre M n S|^k) := by
    have h₁ := part_le M t S
    have h₂ := pre_le_part M S hn
    have h₃ := abs_sub_pow_le (Grid.F S - a) (Grid.F S - part M t S) k
    rw [sub_sub_sub_cancel_left] at h₃
    refine h₃.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact (sub_le_sub_left h₂ _).trans (le_abs_self _)
  refine ((Grid.law M (n+1)).avg_mono he).trans ?_
  rw [FiniteLaw.avg_const_mul,FiniteLaw.avg_add,powerCost,mul_assoc,add_mul,mul_assoc,add_mul,
    mul_assoc,← mul_pow]
  have hu : 1 ≤ (Real.sqrt t)^k := one_le_pow₀ ht'
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (hm.trans ?_) ((unit_grid_moment hM n k).trans
    (le_mul_of_one_le_right (unitCost_nonneg k) hu))
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _) hC
  · exact (pow_le_pow_left₀ (abs_nonneg _) ha _).trans (le_mul_of_one_le_right (by positivity) hu)

theorem Process.centered_moments (h : Process P A volume) (g : Grid.Absolute μ v) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      Integrable (fun ω => |F A ω t - m P A t|^k) P ∧
      (∫ ω, |F A ω t - m P A t|^k ∂P) ≤ C * (Real.sqrt t)^k := by
  obtain ⟨C,hC,hg⟩ := Grid.centered_moments k
  refine ⟨powerCost k C,powerCost_nonneg k hC,fun t ht => ?_⟩
  let n := ⌊t⌋₊
  let M (i : ℕ) := i + ((n+1)^3 + 1)
  have hM (i : ℕ) : 0 < M i := by unfold M; omega
  have hf (i : ℕ) : (n+1)^3 ≤ M i := by unfold M; omega
  have hm : Tendsto M atTop atTop := tendsto_add_atTop_nat _
  have hn := Nat.floor_le (zero_le_one.trans ht)
  refine h.raster_bound (N := n+1) (((h.F_coord t).sub_const _).abs.pow_const k)
    (ae_of_all _ fun ω => pow_nonneg (abs_nonneg _) _) M hM
    (fun i S => |part (M i) t S - m P A t|^k) ?_ ?_ ?_
  · filter_upwards [h.raster_window (floor_upper t) 0] with ω hω
    filter_upwards [hm.eventually hω] with i hi
    rw [show atCell (M i) 0 = 0 by simp [atCell]] at hi
    exact le_of_eq (congrArg (fun x => |x - m P A t|^k) hi.symm)
  · exact fun _ _ _ => pow_nonneg (abs_nonneg _) _
  · exact fun i => part_moment (hM i) ht hn
      (h.mean_mesh_gap g (hM i) (hf i) ht hn (Nat.lt_floor_add_one t).le) hC hg

/-- Lemma 3.2, with constants in both asymptotic estimates made explicit. -/
theorem Process.lemma32 (h : Process P A volume) :
    ∃ μ v : ℝ, 0 < μ ∧ 0 ≤ v ∧ Rates P A μ v ∧
      (∀ t : ℝ, 1 ≤ t → |m P A t - μ*t| ≤ 584 ∧
        |V P A t - v*t| ≤ 2200000 * Real.sqrt t) ∧
      ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
        Integrable (fun ω => |F A ω t - m P A t|^(2*p)) P ∧
        (∫ ω, |F A ω t - m P A t|^(2*p) ∂P) ≤ C*t^p := by
  obtain ⟨μ,v,g,_⟩ := Grid.absolute_rates
  refine ⟨μ,v,g.strict.1,g.strict.2.2.le,h.rates g,fun _ ht =>
    ⟨h.mean_estimate g (zero_le_one.trans ht),h.variance_estimate g ht⟩,fun p => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.centered_moments g (2*p)
  refine ⟨C,hC,fun t ht => ⟨(hc t ht).1,?_⟩⟩
  have ha := (hc t ht).2
  rwa [pow_mul (Real.sqrt t),Real.sq_sqrt (zero_le_one.trans ht)] at ha

end
end FirstBatch.IV.Poisson
