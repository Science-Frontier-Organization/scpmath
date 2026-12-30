import FirstBatch.IV.CLTScalar
import Mathlib.Probability.Integration

/-! # IV §4.2. Independent increments and product test functions -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal

namespace FirstBatch.IV.Grid
noncomputable section


variable {d : ℕ} {M N : ℕ → ℕ} {μ v : ℝ}

abbrev Vector (d : ℕ) := Fin d → ℝ

def tensor (f : Fin d → ℝ → ℝ) (x : Vector d) := ∏ i, f i (x i)

def isolated (μ v : ℝ) (M n : ℕ) (s t : ℝ) (S : Config) :=
  scaled μ v n (meshTime n t - meshTime n s)
    (F (S ∩ window (meshTime n s*M) (meshTime n t*M)))

def pieces (μ v : ℝ) (M n : ℕ) (s t : Vector d) (S : Config) : Vector d :=
  fun i => isolated μ v M n (s i) (t i) S

def diffVec (s t : Vector d) (B : Trajectory) : Vector d := fun i => B (t i) - B (s i)

def Separated (s t : Vector d) :=
  ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i

def Inside (s t : Vector d) :=
  ∀ i, 0 ≤ s i ∧ s i < t i ∧ t i ≤ 1

lemma product_law {ι : Type*} (p : Chances Edge) (C : Finset Edge)
    (A : ι → Finset Edge) (f : ι → Config → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hc : ∀ i, A i ⊆ C) (I : Finset ι) :
    (bits p C).avg (fun S => ∏ i ∈ I, f i (S ∩ A i)) =
      ∏ i ∈ I, (bits p (A i)).avg (f i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let D := I.biUnion A
    let g := fun S : Config => ∏ j ∈ I, f j (S ∩ A j)
    have hD : D ⊆ C := biUnion_subset.mpr fun _ _ => hc _
    have dis : Disjoint (A i) D :=
      (disjoint_biUnion_right ..).mpr fun j hj => hd i j (fun e => hi (e ▸ hj))
    have eq (S : Config) : g (S ∩ D) = g S := by
      unfold g
      refine prod_congr rfl fun j hj => ?_
      rw [inter_assoc,inter_eq_right.mpr (subset_biUnion_of_mem A hj)]
    have h := avg_bits_independent_of_subset p dis (union_subset (hc i) hD) (f i) g
    rw [← avg_bits_restrict p hD] at h
    simp only [eq] at h
    simp only [prod_insert hi,← ih]
    exact h

lemma pieces_product {s t : Vector d} (hs : Inside s t) (hd : Separated s t)
    (M n : ℕ) (f : Fin d → ℝ → ℝ) :
    (law M n).avg (fun S => tensor f (pieces μ v M n s t S)) =
      ∏ i, (law M (meshTime n (t i) - meshTime n (s i))).avg
        (fun S => f i (scaled μ v n (meshTime n (t i) - meshTime n (s i)) (F S))) := by
  let A (i : Fin d) := window (meshTime n (s i)*M) (meshTime n (t i)*M)
  let g (i : Fin d) (S : Config) :=
    f i (scaled μ v n (meshTime n (t i) - meshTime n (s i)) (F S))
  have hc (i : Fin d) : A i ⊆ window 0 (n*M) :=
    window_mono (Nat.zero_le _) (Nat.mul_le_mul_right _ (mesh_le n (hs i).2.2))
  have hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rcases hd i j hij with h|h
    · exact window_disjoint (Nat.mul_le_mul_right M (mesh_mono n h))
    · exact (window_disjoint (Nat.mul_le_mul_right M (mesh_mono n h))).symm
  refine (product_law (base M) _ A g hdis hc univ).trans ?_
  refine prod_congr rfl fun i _ => ?_
  have h := avg_F_shift M (meshTime n (s i)) (meshTime n (t i) - meshTime n (s i))
    (fun y => f i (scaled μ v n (meshTime n (t i) - meshTime n (s i)) y))
  rw [Nat.add_sub_of_le (mesh_mono n (hs i).2.1.le)] at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {B : Ω → Trajectory} {s t : Vector d}

lemma diff_measurable (h : StandardBrownian Q B 1) (hs : Inside s t) (i : Fin d) :
    Measurable (fun ω => diffVec s t (B ω) i) := by
  obtain ⟨a,b,c⟩ := hs i
  exact (h.coord _ ⟨a.trans b.le,c⟩).sub (h.coord _ ⟨a,b.le.trans c⟩)

lemma brownian_product (h : StandardBrownian Q B 1) (hs : Inside s t) (hd : Separated s t)
    {f : Fin d → ℝ → ℝ} (hf : ∀ i, Test (f i)) :
    (∫ ω, tensor f (diffVec s t (B ω)) ∂Q) =
      ∏ i, ∫ y, f i y ∂normal (t i-s i) := by
  let X (i : Fin d) (ω : Ω) := f i (diffVec s t (B ω) i)
  have hm (i : Fin d) : Measurable (X i) :=
    (hf i).smooth.continuous.measurable.comp (diff_measurable h hs i)
  have hp (i : Fin d) (ω : Ω) : 0 ≤ X i ω := ((hf i).range _).1
  have hi : iIndepFun (fun i ω => ENNReal.ofReal (X i ω)) Q :=
    (h.independent d s t hs hd).comp (fun i z => ENNReal.ofReal (f i z))
      (fun i => (hf i).smooth.continuous.measurable.ennreal_ofReal)
  have h₁ : Measurable (fun ω => ∏ i, X i ω) := Finset.measurable_prod _ fun i _ => hm i
  change (∫ ω, ∏ i, X i ω ∂Q) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => prod_nonneg fun i _ => hp i ω)
    h₁.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_prod_of_nonneg (s := univ) (f := fun i => X i _)
    (fun i _ => hp i _)]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
    (fun i => (hm i).ennreal_ofReal),ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hp i)) (hm i).aestronglyMeasurable]
  have e : normal (t i-s i) = Q.map (fun ω => diffVec s t (B ω) i) :=
    (h.increments _ _ (hs i).1 (hs i).2.1.le (hs i).2.2).symm
  rw [e,integral_map (diff_measurable h hs i).aemeasurable
    (hf i).smooth.continuous.aestronglyMeasurable]

/-- Joint convergence on products of smooth cutoff functions for arbitrary
disjoint windows, before putting back the crossing defects. -/
theorem tensor_limit (a : Absolute μ v) (h : StandardBrownian Q B 1)
    (hn : Tendsto N atTop atTop) (hM : ∀ i, 0 < M i) (hd : ∀ i, (N i)^3 ≤ M i)
    (hs : Inside s t) (hj : Separated s t) {f : Fin d → ℝ → ℝ} (hf : ∀ i, Test (f i)) :
    Tendsto (fun i => (law (M i) (N i)).avg (fun S => tensor f (pieces μ v (M i) (N i) s t S)))
      atTop (𝓝 (∫ ω, tensor f (diffVec s t (B ω)) ∂Q)) := by
  simp_rw [pieces_product hs hj,brownian_product h hs hj hf]
  refine tendsto_finset_prod _ ?_
  intro j _
  obtain ⟨hsj,hj,hj'⟩ := hs j
  exact scalar_limit a (hf j) hn hM hd (fun i =>
    (Nat.sub_le _ _).trans (mesh_le (N i) hj')) (sub_nonneg.mpr hj.le)
    (mesh_gap_limit hn hsj hj.le)


end
end FirstBatch.IV.Grid
