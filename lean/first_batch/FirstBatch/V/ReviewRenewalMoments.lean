import FirstBatch.V.ReviewRenewal
import FirstBatch.V.AuditChecks
import FirstBatch.V.AuditSynthetic

/-! # Normalisation and the two independently computed variance columns -/

namespace FirstBatch.V.Audit.Renewal
open MeasureTheory Finset
noncomputable section
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
variable {X Z : α → ℝ} {h b : ℝ}

/-- The expression called observed in src/retry.py. -/
def Row.observed (r : Row) (n : ℕ) := (r.u - r.ss/n) / (n*((n:ℝ)-1))

lemma algebra {n u ss d A B : ℝ} (hn : 1 < n)
    (hu : u/n = A) (hs : ss/n^2 = B + d/n) (hd : d = A-B) :
    (u - ss/n) / (n*(n-1)) = d/n := by
  have hp : 0 < n := by linarith
  have hn' : 0 < n-1 := by linarith
  rw [div_eq_iff hp.ne'] at hu
  rw [div_eq_iff (by positivity : n^2 ≠ 0)] at hs
  rw [hu,hs,hd]
  field_simp
  ring

lemma slice_ss (X : α → ℝ) (Z : α → ℝ) (b : ℝ) (n : ℕ) :
    (table μ X Z b n).ss / (n:ℝ)^2 =
      ∫ w, avg Z n w ^ 2 ∂slice μ X b n := by
  simp only [table,avg,div_pow,integral_div]

theorem observed_slice (c : Cost X h) (hb : 0 ≤ b) (hz : MemLp Z 2 μ)
    {n : ℕ} (hn : 2 ≤ n) :
    (table μ X Z b n).observed n = ∫ w, diff Z w / n ∂slice μ X b n := by
  have r := slice_mean μ c hb (show 0 < n by omega) hz.integrable_sq
  unfold avg at r
  rw [integral_div] at r
  have s := (slice_ss μ X Z b n).trans (slice_second μ c hb hn hz)
  rw [integral_div] at s
  rw [Row.observed,integral_div]
  exact algebra (by exact_mod_cast show 1 < n from hn) r s (diff_mean μ c hb hn hz)

theorem observed_variance (c : Cost X h) (hm : 2*h ≤ b) (mz : Measurable Z)
    (hz : MemLp Z 2 μ) :
    (∑ n ∈ Icc 2 ⌊b⌋₊, (table μ X Z b n).observed n) =
      variance (stopped X Z b) (iid μ) := by
  have hb : 0 ≤ b := by linarith [c.height μ]
  have q := partition μ c hb (two_lower c hb hm) (fun n w => diff Z w / n)
    (fun _ => (diff_int μ hz).div_const _)
  rw [stopped_var μ c hb hm mz hz,q.2]
  exact sum_congr rfl fun n hn => observed_slice μ c hb hz (mem_Icc.mp hn).1

theorem centered_variance (c : Cost X h) (hm : 2*h ≤ b) (mz : Measurable Z)
    (hz : MemLp Z 2 μ) :
    (∑ n ∈ Icc 2 ⌊b⌋₊, (table μ X Z b n).ss / (n:ℝ)^2) - (∫ x, Z x ∂μ)^2 =
      variance (stopped X Z b) (iid μ) := by
  have hb : 0 ≤ b := by linarith [c.height μ]
  have p := partition μ c hb (two_lower c hb hm) (fun n w => avg Z n w ^ 2)
    (fun n => (avg_lp μ hz n).integrable_sq)
  have hw := unbiased μ c hb (show h ≤ b by linarith) mz (hz.integrable one_le_two)
  rw [var_eq _ (stopped_lp μ c hb hz),hw.2]
  congr 1
  exact (sum_congr rfl fun n _ => slice_ss μ X Z b n).trans p.2.symm

def rowsMatch (X Z : α → ℝ) (b : ℝ) :=
  let r := table μ X Z b
  let V := variance (stopped X Z b) (iid μ)
  (∑ n ∈ Icc 0 ⌊b⌋₊, (r n).p) = 1 ∧
  (∑ n ∈ Icc 1 ⌊b⌋₊, (r n).s / n) = ∫ x, Z x ∂μ ∧
  (∑ n ∈ Icc 2 ⌊b⌋₊, (r n).ss / (n:ℝ)^2) - (∫ x, Z x ∂μ)^2 = V ∧
  (∑ n ∈ Icc 2 ⌊b⌋₊, (r n).observed n) = V

/-- All 225 original variance checks and the 12 two-atom checks. -/
theorem exact_run {s : Scenario} (h : s ∈ samples ++ correlated) :
    rowsMatch (s.p.law (conditions h).1) s.p.X (Lottery.Z s.y) s.m := by
  let v := (conditions h).1
  have c := s.p.cost v
  have a : 2*(s.p.h:ℝ) ≤ s.m := by exact_mod_cast (conditions h).2.1
  have mz := (Lottery.bound_fin (Lottery.Z s.y)).meas
  have t := s.p.lpZ v s.y
  exact ⟨normalized _ c (Nat.cast_nonneg _) _,
    table_mean _ c (by linarith [Nat.cast_nonneg (α:=ℝ) s.p.h] : (s.p.h:ℝ) ≤ s.m)
      mz (t.integrable one_le_two),centered_variance _ c a mz t,
    observed_variance _ c a mz t⟩

def rolled (P : Measure Case) [IsProbabilityMeasure P] (m H : ℕ) :=
    let R := experiment P
    let r := table R (cost H)
    (∑ n ∈ Icc 0 m, (r (obs H) m n).p) = 1 ∧
    (∀ n, (r (obs H) m n).p =
      (iid R).real {w | spent (cost H) n w ≤ m} - (iid R).real {w | spent (cost H) (n+1) w ≤ m}) ∧
    (∑ n ∈ Icc 1 m, (r (obs H) m n).s / n) = lowerMean (some H) P ∧
    (∑ n ∈ Icc 1 m, (r (proxy H) m n).s / n) = mass (some H) (marginal P)

theorem roll {m H : ℕ} (P : Measure Case) [IsProbabilityMeasure P] (h : 0 < H) (e : H ≤ m) :
    rolled P m H := by
  unfold rolled
  have c := cost_bounds h
  have a : (H:ℝ) ≤ m := by exact_mod_cast e
  have b := Nat.cast_nonneg (α:=ℝ) m
  refine ⟨?_,fun n => (table_probability _ _ _ _ _).trans (renewal_mass _ c b n),?_,?_⟩
  · simpa using normalized (experiment P) c b (obs H)
  · simpa using (table_mean _ c a (meas_obs H)
      ((obs_lp P H).integrable one_le_two)).trans (obs_mean P H)
  · simpa using (table_mean _ c a (meas_proxy H)
      ((proxy_lp P H).integrable one_le_two)).trans (proxy_mean P h)

theorem roll540 (i : Fin 5) (b : Fin 27) (j : Fin 4) :
    rolled (baseLaw i) (b.val+1) (cutoff (oldCap j) (b.val+1)) := by
  apply roll _ _ (cutoff_le _ _)
  fin_cases j <;> simp [cutoff,oldCap]

end
end FirstBatch.V.Audit.Renewal
