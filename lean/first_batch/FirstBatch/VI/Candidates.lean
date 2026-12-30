import FirstBatch.VI.Telescoping

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Filter Topology

variable {f : Language} {h K U : ℕ → ℕ} {a b c : ℝ}

theorem iter_budget {k} (hk : LogMap K) (w : Limited k f) (j : ℕ) :
    Limited (fun n => k (K^[j] n)) (iter K f j) := by
  induction j with
  | zero => exact w
  | succ j ih =>
    rw [Function.iterate_succ]
    exact log_budget hk ih

namespace Admissible
variable (p : Admissible h a b K U)
include p

theorem cap (hc : 0 < c) :
    ∃ j₀ : ℕ, c * (limsup (ratio h K) atTop)^j₀ < b := by
  obtain ⟨j,z⟩ := exists_pow_lt_of_lt_one (div_pos (p.left.trans_lt p.gap) hc) p.upper
  exact ⟨j,by rw [mul_comm]; exact (lt_div_iff₀ hc).mp z⟩

theorem reaches (w : R h c f) (hc : 0 < c) {j₀ : ℕ}
    (gap : c * (limsup (ratio h K) atTop)^j₀ < b) : R h b (iter K f j₀) := by
  have g := (p.eq3 j₀).trans_lt ((lt_div_iff₀ hc).mpr ((mul_comm ..).trans_lt gap))
  have ub : IsBoundedUnder (· ≤ ·) atTop (ratio h (K^[j₀])) :=
    ⟨1^j₀,eventually_map.mpr (p.product_bound p.upper j₀)⟩
  apply eventual_rate _ (iter_budget p.fst w j₀)
  filter_upwards [eventually_lt_of_limsup_lt g ub,
    p.grows.eventually (eventually_gt_atTop 0)] with n he hn
  have r := (div_lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < h n) hc).mp he
  apply Nat.floor_mono
  rw [mul_comm c]
  exact r.le

/-- The finite list of Remark 5.5 for any supplied bound j₀.
Minimality here is a mathematical predicate on language classes. -/
theorem candidates (w : R h c f) (hc : 0 < c) (lo : ¬ R h a f) {j₀ : ℕ}
    (gap : c * (limsup (ratio h K) atTop)^j₀ < b) :
    ∃ j ≤ j₀, R h b (iter K f j) ∧ ¬ R h a (iter K f j) ∧
      (∀ i < j, ¬ R h b (iter K f i)) ∧
      (L f → L (iter K f j)) ∧
      ((∀ n, K n ≤ n) → Network.UniformAC f → Network.UniformAC (iter K f j)) := by
  classical
  have e : ∃ i, R h b (iter K f i) := ⟨j₀,p.reaches w hc gap⟩
  have first : ∀ i < Nat.find e, ¬ R h b (iter K f i) := fun _ v => Nat.find_min e v
  refine ⟨Nat.find e,Nat.find_min' e (p.reaches w hc gap),Nat.find_spec e,?_,
    first,fun l => iter_L p.fst l _,fun le z => Network.iterate_uniform p.fst le z _⟩
  intro small
  cases u : Nat.find e with
  | zero => rw [u] at small; exact lo small
  | succ i =>
    rw [u] at small
    exact first i (by omega) (backward p.toPair small)

#print axioms candidates
end Admissible
end
end FirstBatch.VI
