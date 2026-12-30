import FirstBatch.VI.Simulate
import FirstBatch.VI.Patch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
open Filter Topology

/-!
Paper VI, Theorem 5.2. We can avoid telescoping products by passing
one eventual estimate through the class at each invocation of the compiler.
The proof works with an eventual two-sided comparison, also for oscillating ratios.
-/
namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe

noncomputable section
def rate (h : ℕ → ℕ) (a : ℝ) (n : ℕ) := ⌊a * (h n : ℝ)⌋₊
def R (h : ℕ → ℕ) (a : ℝ) := Limited (rate h a)
def Star (h : ℕ → ℕ) : ClassOf := fun f => ∃ c : ℝ, 0 < c ∧ R h c f

def Meet (A B : ClassOf) : ClassOf := fun f => A f ∧ B f
def ratio (h K : ℕ → ℕ) (n : ℕ) := (h (K n) : ℝ) / h n

structure Pair (h : ℕ → ℕ) (a b : ℝ) (K U : ℕ → ℕ) : Prop where
  fst : LogMap K
  snd : LogMap U
  inv : ∀ᶠ n in atTop, K n ≤ n ∧ n ≤ U n ∧ K (U n) = n
  estimates : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
    ∀ᶠ n in atTop, a * h n ≤ b * h (K n) ∧ (h (K n) : ℝ) ≤ r * h n

variable {h K U : ℕ → ℕ} {a b c r : ℝ} {f : Language}

theorem Pair.of_bounds (ha : 0 ≤ a) (hab : a < b)
    (hk : LogMap K) (hu : LogMap U)
    (inv : ∀ᶠ n in atTop, K n ≤ n ∧ n ≤ U n ∧ K (U n) = n)
    (hr : r < 1) (est : ∀ᶠ n in atTop, a/b < ratio h K n ∧ ratio h K n < r) :
    Pair h a b K U := by
  have hb := ha.trans_lt hab
  obtain ⟨n,h₁,h₂⟩ := est.exists
  refine ⟨hk,hu,inv,r,((div_nonneg ha hb.le).trans h₁.le).trans h₂.le,hr,?_⟩
  filter_upwards [est] with n hn
  have pos : 0 < (h n : ℝ) := by
    have hv := (div_nonneg ha hb.le).trans_lt hn.1
    by_contra bad
    have z := le_antisymm (not_lt.mp bad) (Nat.cast_nonneg (h n))
    simp [ratio,z] at hv
  have p := (div_lt_div_iff₀ hb pos).mp hn.1
  exact ⟨by linarith,((div_lt_iff₀ pos).mp hn.2).le⟩

theorem Pair.of_limit (ha : 0 ≤ a) (hab : a < b)
    (hk : LogMap K) (hu : LogMap U)
    (inv : ∀ᶠ n in atTop, K n ≤ n ∧ n ≤ U n ∧ K (U n) = n)
    (lo : a/b < r) (hi : r < 1) (lim : Tendsto (ratio h K) atTop (𝓝 r)) :
    Pair h a b K U := by
  obtain ⟨s,rs,hs⟩ := exists_between hi
  exact .of_bounds ha hab hk hu inv hs
    (((tendsto_order.mp lim).1 _ lo).and ((tendsto_order.mp lim).2 _ rs))

theorem Pair.of_liminf_limsup (ha : 0 ≤ a) (hab : a < b)
    (hk : LogMap K) (hu : LogMap U)
    (inv : ∀ᶠ n in atTop, K n ≤ n ∧ n ≤ U n ∧ K (U n) = n)
    (bounded : IsBoundedUnder (· ≤ ·) atTop (ratio h K))
    (lo : a/b < liminf (ratio h K) atTop) (hi : limsup (ratio h K) atTop < 1) :
    Pair h a b K U := by
  have bdd : IsBoundedUnder (· ≥ ·) atTop (ratio h K) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun n => by change 0 ≤ ratio h K n; unfold ratio; positivity)⟩
  obtain ⟨s,rs,hs⟩ := exists_between hi
  exact .of_bounds ha hab hk hu inv hs
    ((eventually_lt_of_lt_liminf lo bdd).and (eventually_lt_of_limsup_lt rs bounded))

theorem Pair.clip (p : Pair h a b K U) : Pair h a b (fun n => min (K n) n) U := by
  obtain ⟨r,hr,hr',est⟩ := p.estimates
  refine ⟨p.fst.post (F:=fun n m => min m n) (fun x y => y.min x),p.snd,?_,r,hr,hr',?_⟩
  · filter_upwards [p.inv] with n hn
    exact ⟨min_le_right ..,hn.2.1,by simp [hn.2.2,min_eq_left hn.2.1]⟩
  · filter_upwards [est,p.inv] with n he hn
    simpa only [min_eq_left hn.1] using he

theorem rate_mono (ab : a ≤ b) : Phase7B.Sub (R h a) (R h b) :=
  limited_mono _ _ (fun _ => Nat.floor_mono (mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg _)))

theorem to_star (hf : R h a f) : Star h f :=
  ⟨max a 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),rate_mono (le_max_left ..) f hf⟩

theorem eventual_rate {k l : ℕ → ℕ} (bound : ∀ᶠ n in atTop, k n ≤ l n)
    (hf : Limited k f) : Limited l f := eventually_mono (eventually_atTop.mp bound) f hf

theorem backward (p : Pair h a b K U) (hyp : R h a (changed K f)) :
    R h b f := by
  obtain ⟨r,_,_,est⟩ := p.estimates
  obtain ⟨N,hN⟩ := eventually_atTop.mp est
  have bound : ∀ᶠ n in atTop, rate h a (U n) ≤ rate h b n := by
    filter_upwards [p.inv,eventually_ge_atTop N] with n hn le
    have h' := (hN (U n) (le.trans hn.2.1)).1
    rw [hn.2.2] at h'
    exact Nat.floor_mono h'
  have eq : TailEq (changed U (changed K f)) f := by
    apply eventually_atTop.mp
    filter_upwards [p.inv] with n hn
    exact fun x => double_eq U K f x hn.2.2 hn.2.1
  exact patch_budget eq (eventual_rate bound (log_budget p.snd hyp))

def iter (K : ℕ → ℕ) (f : Language) : ℕ → Language
  | 0 => f
  | j+1 => changed K (iter K f j)

theorem iter_L (hk : LogMap K) (hf : L f) (j : ℕ) : L (iter K f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact log_L hk ih

theorem iter_AC (hk : LogMap K) (short : ∀ n, K n ≤ n) (hf : AC f) (j : ℕ) :
    AC (iter K f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact ac_prefix hk short ih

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
    apply eventual_rate _ (log_budget p.fst ih)
    filter_upwards [est] with n hn
    apply Nat.floor_mono
    rw [pow_succ, ← mul_assoc c (r^j) r, mul_assoc (c*r^j)]
    exact mul_le_mul_of_nonneg_left hn.2 (by positivity)

theorem saturation_witness (p : Pair h a b K U) (hb : 0 < b)
    (star : Star h f) (lo : ¬R h a f) :
    ∃ j, R h b (iter K f j) ∧ ¬R h a (iter K f j) ∧
      (L f → L (iter K f j)) ∧ ((∀ n, K n ≤ n) → AC f → AC (iter K f j)) := by
  obtain ⟨j,hj⟩ := eventually_below p hb star
  suffices ∃ i, R h b (iter K f i) ∧ ¬R h a (iter K f i) by
    obtain ⟨i,u,v⟩ := this
    exact ⟨i,u,v,fun lf => iter_L p.fst lf i,fun s cf => iter_AC p.fst s cf i⟩
  induction j with
  | zero => exact ⟨0,hj,lo⟩
  | succ j ih =>
    by_cases h' : R h a (iter K f (j+1))
    · exact ih (backward p h')
    · exact ⟨j+1,hj,h'⟩

theorem theorem52 (p : Pair h a b K U) (ha : 0 ≤ a) (ab : a < b) :
    (R h a = R h b ↔ R h a = Star h) ∧
    (Meet L (R h a) = Meet L (R h b) ↔ Phase7B.Sub (Meet L (Star h)) (R h a)) := by
  have mono := rate_mono (h:=h) ab.le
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
      exact propext ⟨mono f,fun hf => eq.symm ▸ to_star hf⟩
  · constructor
    · rintro eq f ⟨lf,hf⟩
      by_contra lo
      obtain ⟨j,x,y,z,_⟩ := saturation_witness p (ha.trans_lt ab) hf lo
      have u : Meet L (R h b) (iter K f j) := ⟨z lf,x⟩
      rw [← eq] at u
      exact y u.2
    · intro c
      funext f
      exact propext ⟨fun u => ⟨u.1,mono _ u.2⟩,fun v => ⟨v.1,c _ ⟨v.1,to_star v.2⟩⟩⟩

#print axioms saturation_witness
#print axioms theorem52
end
end FirstBatch.VI
