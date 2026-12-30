import FirstBatch.VI.Deterministic
import FirstBatch.VI.Saturation

/-!
# VI, Remark 6.9(2) — deterministic saturation

The least iteration index below is minimized over the deterministic
class itself. No equality between that index and the nondeterministic
index is used. Eventual inclusions use the finite control construction.
-/

namespace FirstBatch.VI.D
open Phase7B Phase7B.Uniform Phase7B.Probe Filter Topology
noncomputable section

def R (h : ℕ → ℕ) (a : ℝ) := D (rate h a)
def Star (h : ℕ → ℕ) : ClassOf := fun f => ∃ c : ℝ, 0 < c ∧ R h c f
def Strict (h : ℕ → ℕ) (a b : ℝ) :=
  Phase7B.Proper (R h a) (R h b) ∧
  ∃ f, L f ∧ AC f ∧ R h b f ∧ ¬ R h a f

variable {h K U : ℕ → ℕ} {a b c : ℝ} {f : Language}

theorem rate_mono (ab : a ≤ b) : Phase7B.Sub (R h a) (R h b) :=
  mono (fun _ => Nat.floor_mono (mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg _)))

theorem to_star (hf : R h a f) : Star h f :=
  ⟨max a 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),rate_mono (le_max_left ..) f hf⟩

theorem eventual_rate {k l : ℕ → ℕ} (bound : ∀ᶠ n in atTop, k n ≤ l n)
    (hf : D k f) : D l f := eventually_mono (eventually_atTop.mp bound) f hf

theorem backward (p : Pair h a b K U) (hyp : R h a (changed K f)) : R h b f := by
  obtain ⟨_,_,_,est⟩ := p.estimates
  obtain ⟨N,hN⟩ := eventually_atTop.mp est
  have both : ∀ᶠ n in atTop,
      (∀ x, changed U (changed K f) n x ↔ f n x) ∧ rate h a (U n) ≤ rate h b n := by
    filter_upwards [p.inv,eventually_ge_atTop N] with n hn le
    have h' := (hN (U n) (le.trans hn.2.1)).1
    rw [hn.2.2] at h'
    exact ⟨fun x => double_eq U K f x hn.2.2 hn.2.1,Nat.floor_mono h'⟩
  obtain ⟨M,g⟩ := eventually_atTop.mp both
  exact transfer (simulate p.snd hyp) (N:=M) (fun n e => (g n e).1) (fun n e => (g n e).2)

theorem eventually_below (p : Pair h a b K U) (hb : 0 < b) (star : Star h f) :
    ∃ j, R h b (iter K f j) := by
  obtain ⟨c,hc,mem⟩ := star
  obtain ⟨r,hr,hr',est⟩ := p.estimates
  obtain ⟨j,small⟩ := exists_pow_lt_of_lt_one (div_pos hb hc) hr'
  refine ⟨j,rate_mono (a:=c*r^j) (by rw [mul_comm]; exact ((lt_div_iff₀ hc).mp small).le) _ ?_⟩
  clear small
  induction j with
  | zero => simpa only [pow_zero,mul_one,iter] using mem
  | succ j ih =>
    apply eventual_rate _ (simulate p.fst ih)
    filter_upwards [est] with n hn
    apply Nat.floor_mono
    rw [pow_succ,← mul_assoc c (r^j) r,mul_assoc (c*r^j)]
    exact mul_le_mul_of_nonneg_left hn.2 (by positivity)

/-- Theorem 5.2(3) with the least successful deterministic index. -/
theorem saturation_witness (p : Pair h a b K U) (hb : 0 < b)
    (star : Star h f) (lo : ¬ R h a f) :
    ∃ j, R h b (iter K f j) ∧ ¬ R h a (iter K f j) ∧
      (∀ i, i < j → ¬ R h b (iter K f i)) ∧ L (iter K f j) ∧
      ((∀ n, K n ≤ n) → AC f → AC (iter K f j)) := by
  classical
  have ex := eventually_below p hb star
  let j := Nat.find ex
  have hj : R h b (iter K f j) := Nat.find_spec ex
  have min : ∀ i, i < j → ¬ R h b (iter K f i) := fun _ hi => Nat.find_min ex hi
  refine ⟨j,hj,?_,min,in_L hj,fun s cf => iter_AC p.fst s cf j⟩
  intro small
  cases e : j with
  | zero =>
    rw [e] at small
    exact lo small
  | succ i =>
    rw [e] at small min
    exact min i (Nat.lt_succ_self i) (backward p small)

theorem theorem52 (p : Pair h a b K U) (ha : 0 ≤ a) (ab : a < b) :
    (R h a = R h b ↔ R h a = Star h) ∧
    (Meet L (R h a) = Meet L (R h b) ↔ Phase7B.Sub (Meet L (Star h)) (R h a)) := by
  have le := rate_mono (h:=h) ab.le
  constructor
  · constructor
    · intro eq
      funext f
      apply propext
      refine ⟨to_star,fun hf => ?_⟩
      by_contra lo
      obtain ⟨_,x,y,_⟩ := saturation_witness p (ha.trans_lt ab) hf lo
      exact y (eq.symm ▸ x)
    · intro eq
      funext f
      exact propext ⟨le f,fun hf => eq.symm ▸ to_star hf⟩
  · constructor
    · rintro eq f ⟨_,hf⟩
      by_contra lo
      obtain ⟨j,x,y,_,lf,_⟩ := saturation_witness p (ha.trans_lt ab) hf lo
      have u : Meet L (R h b) (iter K f j) := ⟨lf,x⟩
      rw [← eq] at u
      exact y u.2
    · intro c
      funext f
      exact propext ⟨fun u => ⟨u.1,le _ u.2⟩,fun v => ⟨v.1,c _ ⟨v.1,to_star v.2⟩⟩⟩

theorem from_hardness (ha : 0 ≤ a) (ab : a < b)
    (p : Pair h a b K U) (ac : AC f) (upper : Star h f)
    (lower : ¬ R h a f) : Strict h a b := by
  obtain ⟨_,hj,x,_,y,z⟩ := saturation_witness p.clip (ha.trans_lt ab) upper lower
  exact ⟨⟨rate_mono ab.le,_,hj,x⟩,_,y,z (fun n => min_le_right ..) ac,hj,x⟩

#print axioms saturation_witness
#print axioms theorem52
end
end FirstBatch.VI.D
