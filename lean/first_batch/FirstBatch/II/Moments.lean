import FirstBatch.II.Sphere
import Mathlib.Data.Complex.Exponential

/-!
# Random access upper bound, part II

A finite exponential moment argument selects one decoder table that works
for every word and every query. The union bound is over the full cube of
inputs, but the sender only needs to transmit a table index.
-/

namespace FirstBatch.II
open Finset Real
noncomputable section

/-- Selection by averaging over tables, without an independence postulate. -/
theorem select_table {Z R M : Type} [Fintype Z] [Fintype R] [Fintype M] [Nonempty Z]
    (f : R → Z → ℝ) (η : ℝ)
    (h : ∀ r, ∑ z, exp (f r z) ≤ Fintype.card Z * exp (-η))
    (size : (Fintype.card R : ℝ) < exp (Fintype.card M * η)) :
    ∃ g : M → Z, ∀ r, ∑ m, f r (g m) < 0 := by
  classical
  let E := fun g : M → Z => fun r => exp (∑ m, f r (g m))
  have row : ∀ r, ∑ g : M → Z, E g r ≤
      Fintype.card (M → Z) * exp (-(Fintype.card M * η)) := by
    intro r
    calc
      _ = (∑ z, exp (f r z)) ^ (Fintype.card M) := by
        have q := Fintype.prod_sum (fun (_ : M) z => exp (f r z))
        simp only [Finset.prod_const,Finset.card_univ] at q
        simp only [E,exp_sum]
        exact q.symm
      _ ≤ (Fintype.card Z * exp (-η)) ^ (Fintype.card M) :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (h r) _
      _ = _ := by
        rw [mul_pow, ← exp_nat_mul, mul_neg,Fintype.card_fun,Nat.cast_pow]
  by_contra neg
  have lower : ∀ g, 1 ≤ ∑ r, E g r := by
    intro g
    have ex : ∃ r, 0 ≤ ∑ m, f r (g m) := by
      by_contra a
      exact neg ⟨g,fun r => lt_of_not_ge (fun hr => a ⟨r,hr⟩)⟩
    obtain ⟨r,hr⟩ := ex
    have e : 1 ≤ E g r := by simpa [E] using Real.exp_le_exp.mpr hr
    exact e.trans (single_le_sum (f := E g) (fun _ _ => (exp_pos _).le) (mem_univ _))
  have total : (Fintype.card (M → Z) : ℝ) ≤
      Fintype.card R * (Fintype.card (M → Z) * exp (-(Fintype.card M * η))) := by
    calc
      _ = ∑ _g : M → Z, (1:ℝ) := by simp
      _ ≤ ∑ g, ∑ r, E g r := sum_le_sum (fun g _ => lower g)
      _ = ∑ r, ∑ g, E g r := sum_comm
      _ ≤ ∑ _r : R, Fintype.card (M → Z) * exp (-(Fintype.card M * η)) :=
        sum_le_sum (fun r _ => row r)
      _ = _ := by simp
  have cardpos : 0 < (Fintype.card (M → Z) : ℝ) := by exact_mod_cast Fintype.card_pos
  have g := mul_lt_mul_of_pos_right size
    (mul_pos cardpos (exp_pos (-(Fintype.card M * η))))
  rw [mul_left_comm (exp _), ← exp_add, add_neg_cancel, exp_zero,mul_one] at g
  exact not_lt_of_ge total g

variable {k t b : ℕ} {ε : ℝ}

def tilt (k : ℕ) : ℝ := (4*((k:ℝ)+1))⁻¹
def gain (k t : ℕ) : ℝ := (k.choose t : ℝ) * tilt k ^ 2 / 2^k

def score (ε : ℝ) (t : ℕ) (x : Bits k) (i : Fin k) (z : Bits k) : ℝ :=
  if z ∈ sphere x t then tilt k * (err (z i) (x i) - ε) else 0

theorem tilt_pos (k : ℕ) : 0 < tilt k := by unfold tilt; positivity

theorem tilt_bound (k : ℕ) : ((k:ℝ)+1) * tilt k = 1/4 := by
  unfold tilt
  field_simp
  ring

theorem tilt_le (k : ℕ) : tilt k ≤ 1 := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (tilt_pos k).le
  linarith [tilt_bound k]

theorem score_moment_one (h : 0 < ε) (e : ε < 1/2) (x z : Bits k) (i : Fin k) :
    exp (score ε t x i z) ≤ 1 + if z ∈ sphere x t then
      tilt k * (err (z i) (x i) - ε) + tilt k ^ 2 else 0 := by
  unfold score
  split
  · have ha : |err (z i) (x i) - ε| ≤ 1 := by
      rw [abs_le]
      unfold err
      split <;> constructor <;> linarith
    have hb : |tilt k * (err (z i) (x i) - ε)| ≤ tilt k := by
      rw [abs_mul,abs_of_pos (tilt_pos k)]
      exact mul_le_of_le_one_right (tilt_pos k).le ha
    have c := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (hb.trans (tilt_le k)))
    have d := sq_le_sq.mpr (hb.trans (le_abs_self (tilt k)))
    linarith
  · simp

theorem sphere_slack (x : Bits k) (i : Fin k) (ht : (t:ℝ) + 1/2 ≤ k*ε) :
    (∑ z ∈ sphere x t, err (z i) (x i)) - (k.choose t : ℝ)*ε ≤
      -(k.choose t : ℝ) * (2*tilt k) := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have g : (t : ℝ) - k*ε ≤ -(k:ℝ) * (2*tilt k) := by
    linarith [tilt_bound k,tilt_pos k]
  apply le_of_mul_le_mul_left _ hk
  rw [mul_sub,sphere_coordinate]
  linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) (k.choose t))]

theorem score_moment (h : 0 < ε) (e : ε < 1/2) (ht : (t : ℝ) + 1/2 ≤ k*ε)
    (x : Bits k) (i : Fin k) :
    ∑ z, exp (score ε t x i z) ≤ Fintype.card (Bits k) * exp (-(gain k t)) := by
  refine (sum_le_sum (fun z _ => score_moment_one (t := t) h e x z i)).trans ?_
  rw [sum_add_distrib,← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_add_distrib,← Finset.mul_sum,
    sum_sub_distrib,sum_const,card_univ,sphere_size,nsmul_eq_mul,mul_one]
  have hs := mul_le_mul_of_nonneg_left (sphere_slack x i ht) (tilt_pos k).le
  have he : (Fintype.card (Bits k) : ℝ) * gain k t = (k.choose t : ℝ) * tilt k ^ 2 := by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_ofNat,gain]
    field_simp
  have hg := mul_le_mul_of_nonneg_left (add_one_le_exp (-(gain k t)))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Bits k)))
  linarith

def candidates (t : ℕ) (g : Bits b → Bits k) (x : Bits k) :=
  univ.filter (fun m => g m ∈ sphere x t)

theorem score_negative {g : Bits b → Bits k} {x : Bits k} {i : Fin k}
    (h : ∑ m, score ε t x i (g m) < 0) :
    (∑ m ∈ candidates t g x, err (g m i) (x i)) < (candidates t g x).card * ε := by
  unfold score at h
  rw [← sum_filter,← Finset.mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  exact sub_neg.mp (neg_of_mul_neg_right h (tilt_pos k).le)

theorem table_protocol {g : Bits b → Bits k} (hk : 0 < k)
    (h : ∀ x i, ∑ m, score ε t x i (g m) < 0) (coins : Coins) :
    Random coins ε (indexTask k) b := by
  have hn : ∀ x, (candidates t g x).Nonempty := by
    intro x
    have e := score_negative (h x ⟨0,hk⟩)
    by_contra a
    rw [not_nonempty_iff_eq_empty.mp a] at e
    simp at e
  let a := fun x => Law.onSet (candidates t g x) (hn x)
  refine ⟨Unit,inferInstance,Law.pure (),fun _ => a,fun _ => g,fun _ _ _ _ => rfl,?_⟩
  intro x i y hy
  change x i = y at hy
  subst y
  simp only [Law.pure_mean,a,Law.onSet_mean]
  have hc : 0 < ((candidates t g x).card : ℝ) := by exact_mod_cast card_pos.mpr (hn x)
  exact (inv_mul_le_iff₀ hc).mpr (score_negative (h x i)).le

theorem exists_code (h : 0 < ε) (e : ε < 1/2) (hk : 0 < k)
    (ht : (t:ℝ) + 1/2 ≤ k*ε)
    (size : (2:ℝ)^k * k < exp (2^b * gain k t)) (coins : Coins) :
    Random coins ε (indexTask k) b := by
  have g : (Fintype.card (Bits k × Fin k) : ℝ) < exp (Fintype.card (Bits b) * gain k t) := by
    simpa [Bits,Fintype.card_fun] using size
  obtain ⟨a,ha⟩ := select_table (M := Bits b) (fun p : Bits k × Fin k => score ε t p.1 p.2)
    (gain k t) (fun p => score_moment h e ht p.1 p.2) g
  exact table_protocol (g := a) (t := t) hk (fun x i => ha (x,i)) coins

end
end FirstBatch.II
