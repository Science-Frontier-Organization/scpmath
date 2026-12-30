import FirstBatch.V.RetryModel
import FirstBatch.V.Geo

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

open scoped Classical ENNReal

/-- Independent uniforms indexed by the successive paid attempts on a unit. -/
abbrev Tape := ℕ → I
abbrev randomTape := iid (volume : Measure I)
def success (q : I) := {u : I | 0 < (q:ℝ) ∧ (u:ℝ) ≤ q}

lemma meas_success (q : I) : MeasurableSet (success q) :=
  (show MeasurableSet {_u : I | (0:ℝ) < q} from
    measurableSet_lt measurable_const measurable_const).inter
    (measurableSet_le measurable_subtype_coe measurable_const)

lemma prob_success (q : I) : (volume : Measure I).real (success q) = q := by
  rcases q.2.1.eq_or_lt with e|e
  · simp [success,←e]
  · simpa [success,e] using coin q q.2.1 q.2.2

def hits (q : I) (w : Tape) := {n | w n ∈ success q}
def firstTime (q : I) (w : Tape) :=
  if (hits q w).Nonempty then sInf (hits q w) + 1 else 0

theorem never (q : I) (w : Tape) : firstTime q w = 0 ↔ ∀ n, w n ∉ success q := by
  rw [firstTime]
  split_ifs with e
  · obtain ⟨n,h⟩ := e
    exact iff_of_false id (fun g => g n h)
  · exact iff_of_true rfl (fun n g => e ⟨n,g⟩)

theorem first_iff (q : I) (w : Tape) (k : ℕ) :
    firstTime q w = k+1 ↔ w k ∈ success q ∧ ∀ i < k, w i ∉ success q := by
  unfold firstTime
  split_ifs with e
  · rw [Nat.succ.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.sInf_mem e,fun i hi u => not_le_of_gt hi (Nat.sInf_le (s:=hits q w) u)⟩
    · rintro ⟨a,b⟩
      exact le_antisymm (Nat.sInf_le a) (le_of_not_gt fun g => b _ g (Nat.sInf_mem e))
  · exact iff_of_false id (fun g => e ⟨k,g.1⟩)

theorem meas_first : Measurable (fun x : I × Tape => firstTime x.1 x.2) := by
  have h (n : ℕ) : MeasurableSet {x : I × Tape | x.2 n ∈ success x.1} :=
    (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)).inter
      (measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd))
        (measurable_subtype_coe.comp measurable_fst))
  apply measurable_to_countable'
  rintro (_|k)
  · have e : (fun x : I × Tape => firstTime x.1 x.2) ⁻¹' {0} =
        ⋂ n, {x : I × Tape | x.2 n ∈ success x.1}ᶜ := by ext; simp [never]
    rw [e]
    exact MeasurableSet.iInter fun n => (h n).compl
  · have e : (fun x : I × Tape => firstTime x.1 x.2) ⁻¹' {k+1} =
        {x : I × Tape | x.2 k ∈ success x.1} ∩
          ⋂ i ∈ range k, {x : I × Tape | x.2 i ∈ success x.1}ᶜ := by ext; simp [first_iff]
    rw [e]
    exact (h k).inter ((range k).measurableSet_biInter fun i _ => (h i).compl)

theorem first_time_mass (q : I) (k : ℕ) :
    randomTape {w | firstTime q w = k+1} = geo q {k+1} := by
  let S (i : ℕ) := if i = k then success q else (success q)ᶜ
  have m (i) : MeasurableSet (S i) := by
    unfold S; split_ifs
    · exact meas_success _
    · exact (meas_success _).compl
  have e : {w | firstTime q w = k+1} = Set.pi (↑(range (k+1))) S := by
    ext w
    rw [Set.mem_setOf_eq,first_iff]
    constructor
    · rintro ⟨a,b⟩ i hi
      have v := mem_range.mp hi
      by_cases g : i=k
      · simpa [S,g]
      · simpa [S,g] using b i (by omega)
    · intro h
      exact ⟨by simpa [S] using h k (mem_range.mpr (Nat.lt_succ_self _)),
        fun i hi => by simpa [S,hi.ne] using h i (mem_range.mpr (by omega))⟩
  have a : (volume : Measure I) (success q) = ENNReal.ofReal q := by
    rw [←prob_success q,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have b : (volume : Measure I) (success q)ᶜ = ENNReal.ofReal (1-(q:ℝ)) := by
    have v := measureReal_compl (μ:=volume) (meas_success q)
    rw [measureReal_univ_eq_one,prob_success] at v
    rw [←v,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [e,randomTape,iid,Measure.infinitePi_pi _ (fun i _ => m i),prod_range_succ,
    prod_congr (s₂:=range k) (g:=fun _ => (volume : Measure I) (success q)ᶜ) rfl
      (fun i hi => by simp [S,(mem_range.mp hi).ne]),
    prod_const,card_range,b,geo_succ,ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr q.2.2) _),
    ENNReal.ofReal_pow (sub_nonneg.mpr q.2.2)]
  simp [S,a]

end Retry

end
end FirstBatch.V
