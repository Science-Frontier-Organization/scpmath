import FirstBatch.IV.RasterAverage

/-! # Appendix C.4. Fourth-moment estimates without stationarity assumptions -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Poisson
noncomputable section
open Grid


structure Fourth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (C : ℝ) : Prop where
  measurable : AEMeasurable X P
  integrable : Integrable (fun ω => |X ω|^4) P
  bound : (∫ ω, |X ω|^4 ∂P) ≤ C

namespace Fourth
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ} {C D : ℝ}

lemma of_le (h : Fourth P X C) (he : C ≤ D) : Fourth P X D :=
  ⟨h.measurable,h.integrable,h.bound.trans he⟩

lemma congr (h : Fourth P X C) (he : ∀ ω, X ω = Y ω) : Fourth P Y C :=
  (funext he : X = Y) ▸ h

lemma const [IsProbabilityMeasure P] (x : ℝ) :
    Fourth P (fun _ => x) (|x|^4) :=
  ⟨aemeasurable_const,integrable_const _,by simp⟩

lemma dominated {U : Ω → ℝ} (m : AEMeasurable X P) (i : Integrable U P)
    (b : ∀ᵐ ω ∂P, |X ω|^4 ≤ U ω) (h : (∫ ω, U ω ∂P) ≤ C) : Fourth P X C := by
  have hi : Integrable (fun ω => |X ω|^4) P := by
    apply i.mono' (m.abs.pow_const 4).aestronglyMeasurable
    exact b.mono fun ω hω => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ |X ω|^4)]
      exact hω
  exact ⟨m,hi,(integral_mono_ae hi i b).trans h⟩

lemma scale (h : Fourth P X C) (a : ℝ) : Fourth P (fun ω => a*X ω) (|a|^4*C) := by
  refine ⟨h.measurable.const_mul _,?_,?_⟩
  · simp only [abs_mul,mul_pow]
    exact h.integrable.const_mul _
  · simp only [abs_mul,mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.bound (by positivity)

lemma fourth_add (x y : ℝ) : |x+y|^4 ≤ 8*(|x|^4 + |y|^4) := by
  have aux (z : ℝ) : |z|^4 = z^4 := by rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs]
  rw [aux,aux,aux]
  calc
    _ = ((x+y)^2)^2 := by ring
    _ ≤ (2*(x^2+y^2))^2 := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (x-y)]) _
    _ ≤ _ := by nlinarith [sq_nonneg (x^2-y^2)]

lemma add (h : Fourth P X C) (g : Fourth P Y D) :
    Fourth P (fun ω => X ω+Y ω) (8*(C+D)) := by
  refine dominated (h.measurable.add g.measurable)
    ((h.integrable.add g.integrable).const_mul 8) (ae_of_all _ fun ω => fourth_add ..) ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add h.integrable g.integrable]
  exact mul_le_mul_of_nonneg_left (add_le_add h.bound g.bound) (by norm_num)

lemma between (h : Fourth P X C) (g : Fourth P Y D) (m : AEMeasurable Z P)
    (b : ∀ᵐ ω ∂P, X ω ≤ Z ω ∧ Z ω ≤ Y ω) : Fourth P Z (C+D) := by
  refine dominated m (h.integrable.add g.integrable) ?_ ?_
  · filter_upwards [b] with ω hω
    rcases le_total 0 (Z ω) with hz|hz
    · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (abs_nonneg _)
        (by rw [abs_of_nonneg hz]; exact hω.2.trans (le_abs_self _)) _)
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (abs_nonneg _)
        (by rw [abs_of_nonpos hz]; exact (neg_le_neg hω.1).trans (neg_le_abs _)) _)
        (by positivity)
  · simp only [Pi.add_apply]
    rw [integral_add h.integrable g.integrable]
    exact add_le_add h.bound g.bound

end Fourth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud} {μ v : ℝ}

def centeredAt (A : ℕ → Ω → Cloud) (μ : ℝ) (ω : Ω) (t : ℝ) : ℝ := F A ω t - μ*t

def OnIntegers (P : Measure Ω) (A : ℕ → Ω → Cloud) (μ C : ℝ) :=
  ∀ i j : ℕ, i ≤ j → Fourth P
    (fun ω => centeredAt A μ ω j - centeredAt A μ ω i) (C*((j:ℝ)-i)^2)

/-- Grid fourth moments pass to the actual increments by almost sure
eventual equality of the two prefixes and Fatou's lemma. -/
theorem Process.integer_fourth (p : Process P A volume) (g : Absolute μ v) :
    ∃ C, 0 ≤ C ∧ OnIntegers P A μ C := by
  obtain ⟨C,hC,h⟩ := increment_fourth g
  refine ⟨C,hC,?_⟩
  intro i j hij
  have hm : AEMeasurable (fun ω => centeredAt A μ ω j - centeredAt A μ ω i) P :=
    ((p.F_coord j).sub_const _).sub ((p.F_coord i).sub_const _)
  let M (m : ℕ) := m + (j^3+1)
  have hp (m) : 0 < M m := by unfold M; omega
  have hd (m) : j^3 ≤ M m := by unfold M; omega
  have hh : Tendsto M atTop atTop := tendsto_add_atTop_nat _
  let X := fun m S => |prefixValue μ (M m) S j - prefixValue μ (M m) S i|^4
  have hu (m) : (Grid.law (M m) j).avg (X m) ≤ C*((j:ℝ)-i)^2 := by
    have he := h _ _ (hp m) (hd m) i (j-i) (by omega)
    rw [Nat.cast_sub hij,Nat.add_sub_of_le hij] at he
    exact he
  have hr := p.raster_bound (N := j) (hm.abs.pow_const 4)
    (ae_of_all _ fun _ => pow_nonneg (abs_nonneg _) _) M hp X
    (by
      filter_upwards [p.raster_integers j] with ω hω
      filter_upwards [hh.eventually hω] with m he
      simp only [X,prefixValue,pre,centeredAt,he j le_rfl,he i hij,le_refl])
    (fun _ _ _ => pow_nonneg (abs_nonneg _) _) hu
  exact ⟨hm,hr.1,hr.2⟩


end
end FirstBatch.IV.Poisson
