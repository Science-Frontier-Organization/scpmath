import FirstBatch.V.AfterSignals

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval Classical ENNReal
namespace Retry.After


/-! An attempt may be made even on a previously successful case. A
subsequent success gives its indicator but never a new draw of Y.
The terminal records thus include the full paid binary prefix. -/

abbrev observed (w : Space) : Path := observe (history w)
lemma history_meas : Measurable history := stream_meas strip_meas
lemma observed_meas : Measurable observed := meas_observe.comp history_meas
lemma expand_meas : Measurable expand := (expand_law (Measure.dirac (0,0))).measurable

def agrees (w v : Space) (k : ℕ → ℕ) :=
  seeds (observed w) (observed v) ∧
  (∀ i, matchAt (observed w) (observed v) i (k i)) ∧
  (∀ i j, j < k i → answer (v i) j = answer (w i) j)

lemma agrees_le {w v : Space} {k l : ℕ → ℕ} (a : agrees w v k) (h : ∀ i, l i ≤ k i) :
    agrees w v l :=
  ⟨a.1,fun i => record_le _ _ (h i) (a.2.1 i),fun i j e => a.2.2 i j (e.trans_le (h i))⟩

lemma same_bits (q : I) (u : Tape) {x y : Case} {k : ℕ}
    (a : record x k = record y k) (j : ℕ) (hj : j < k) :
    bits q x.1 u j = bits q y.1 u j := by
  have e := record_match a
  by_cases z : hit y.1 k
  · have h : billed x.1 k = billed y.1 k := congrArg Prod.fst a
    rw [billed,billed,if_pos (e.mpr z),if_pos z] at h
    rw [h]
  · have g := mt e.mp z
    unfold hit at z g
    rw [bits,if_pos (by omega),bits,if_pos (by omega)]

/-- With propensities available to the lower-bound oracle, all
additional replies can be simulated from independent seeds. -/
lemma expanded_agree {w v : History} {k : ℕ → ℕ}
    (q : ∀ i, qAt v i = qAt w i) (s : seeds (observe w) (observe v))
    (r : ∀ i, matchAt (observe w) (observe v) i (k i)) :
    agrees (expand w) (expand v) k := by
  have e (i : ℕ) : (expand v i).2 = (expand w i).2 := expand_seed s i
  refine ⟨fun i => congrFun (e i) 0,r,fun i j hj => ?_⟩
  unfold answer
  rw [e i]
  change bits (qAt v i) (delay v i) _ _ = bits (qAt w i) (delay w i) _ _
  rw [q i]
  exact same_bits _ _ (r i) _ hj

/-- No future information is available. Plans for the next tick must
agree on all indistinguishable paid histories, including unsuccessful
retries following the first success. -/
structure Strategy (B : ℝ) (f : Space → ℝ) where
  clock : ℕ → Space → ℕ → ℕ
  initial : ∀ w i, clock 0 w i = 0
  meas : ∀ t i, Measurable fun w => clock t w i
  mono : ∀ w i, Monotone fun t => clock t w i
  unit : ∀ t w n, (∑ i ∈ range n, clock (t+1) w i) ≤ (∑ i ∈ range n, clock t w i)+1
  decide : ∀ t w v, clock t v = clock t w →
    agrees w v (clock t w) → clock (t+1) v = clock (t+1) w
  measurable : Measurable f
  result : ∀ w v, clock ⌊B⌋₊ v = clock ⌊B⌋₊ w → agrees w v (clock ⌊B⌋₊ w) → f v = f w

variable {B : ℝ} {f : Space → ℝ}

def lift {g : Path → ℝ} (a : Adaptive none B g) : Strategy B (g ∘ observed) where
  clock t w := a.clock t (observed w)
  initial w := a.initial (observed w)
  meas t i := (a.meas t i).comp observed_meas
  mono w i := a.mono (observed w) i
  unit t w := a.step t (observed w)
  decide t w v h e := a.causal t (observed w) (observed v) e.1 h e.2.1
  measurable := a.measurable.comp observed_meas
  result w v h e := a.result (observed w) (observed v) e.1 h e.2.1

namespace Strategy
variable (a : Strategy B f)

theorem budget (w : Space) (t : ℕ) (s : Finset ℕ) : (∑ i ∈ s, a.clock t w i) ≤ t := by
  obtain ⟨n,h⟩ := exists_nat_subset_range s
  refine (sum_le_sum_of_subset_of_nonneg h (by intros; exact Nat.zero_le _)).trans ?_
  induction t with
  | zero => simp [a.initial]
  | succ t ih => exact (a.unit t w n).trans (Nat.succ_le_succ ih)

theorem stable_until {w v : Space} {T : ℕ} (e : agrees w v (a.clock T w)) (t : ℕ) (h : t ≤ T) :
    a.clock t v = a.clock t w := by
  induction t with
  | zero => funext i; rw [a.initial,a.initial]
  | succ t ih =>
    exact a.decide _ _ _ (ih (by omega))
      (agrees_le e fun i => a.mono w i (show t ≤ T by omega))

def oracle : Policy (f ∘ expand) where
  effort w := a.clock ⌊B⌋₊ (expand w)
  meas i := (a.meas _ i).comp expand_meas
  output := a.measurable.comp expand_meas
  stable w v q s m :=
    let h := expanded_agree q s m
    let u := a.stable_until h _ le_rfl
    ⟨u,a.result (expand w) (expand v) u h⟩

theorem works (ν : Measure I) (hb : 0 ≤ B) : a.oracle.Works ν B := by
  intro P _ _
  refine ⟨fun _ => B,integrable_const _,by simp,ae_of_all _ fun w s => ?_⟩
  refine le_trans ?_ (Nat.floor_le hb)
  exact_mod_cast a.budget (expand w) ⌊B⌋₊ s

#print axioms works
end Strategy

end Retry.After

end
end FirstBatch.V
