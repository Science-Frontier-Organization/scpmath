import FirstBatch.II.Progression
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Total functions, part IV. No intermediate pure power. -/

namespace FirstBatch.II.Total
open Filter Topology Real

variable {X Y : Type} [Finite X] (A : Machine (X × Y) Bool)

theorem valid_cost (n : ℕ) : Deterministic (task A n) (D (task A n)) := by
  apply minCost.spec
  refine ⟨Nat.card (Word X n),Exact.send_all ?_ (Nat.lt_two_pow_self).le⟩
  intro x y b c h g
  exact Eq.trans (Eq.symm h) g

section Ordered
variable [LinearOrder X]

theorem poly_cost (h : PolynomialCount (canonical A)) :
    ∃ a b : ℝ, ∀ n : ℕ, 0 < n → (D (task A n) : ℝ) ≤ a * log n + b := by
  obtain ⟨c,m,hc,h⟩ := h
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨m / log 2, (m / log 2) * log (2*c) + 1, ?_⟩
  intro n hn
  let z : ℝ := (n : ℝ) * (2*c)
  let u : ℝ := m * log z / log 2
  have bound : ((n + 1) * c : ℕ) ≤ n * (2*c) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hn' (by linarith)
  have hp : 0 < z := zero_lt_one.trans_le hz
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (Nat.cast_nonneg m) (log_nonneg hz)) h2.le
  have power : z^m ≤ (2:ℝ)^⌈u⌉₊ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil u)
  have code : Deterministic (task A n) ⌈u⌉₊ := by
    apply (exact_iff A).mpr
    rw [card_bits]
    refine (h n).trans ((Nat.pow_le_pow_left bound m).trans ?_)
    unfold z at power
    exact_mod_cast power
  have he : (D (task A n) : ℝ) ≤ (⌈u⌉₊ : ℝ) := Nat.cast_le.mpr (minCost.le code)
  refine (he.trans (Nat.ceil_lt_add_one hu).le).trans_eq ?_
  unfold u z
  rw [log_mul (by positivity) (by positivity)]
  ring

theorem exp_cost (h : ExponentialCount (canonical A)) :
    ∃ c d : ℕ, 0 < d ∧ ∀ n, n ≤ D (task A (c+n*d)) := by
  obtain ⟨c,d,hd,h⟩ := h
  refine ⟨c,d,hd,?_⟩
  intro n
  have e := (exact_iff A).mp (valid_cost A (c+n*d))
  rw [card_bits] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((h n).trans e)

end Ordered

theorem dichotomy :
    (∃ a b : ℝ, ∀ n : ℕ, 0 < n → (D (task A n) : ℝ) ≤ a * log n + b) ∨
    (∃ c d : ℕ, 0 < d ∧ ∀ n, n ≤ D (task A (c+n*d))) := by
  classical
  letI := Fintype.ofFinite X
  letI := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  exact (canonical_reg A).growth.imp (poly_cost A) (exp_cost A)

theorem no_intermediate {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ¬ Tendsto (fun n : ℕ => (D (task A n) : ℝ) / (n:ℝ)^r) atTop (𝓝 1) := by
  intro h
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases dichotomy A with ⟨a,b,g⟩ | ⟨c,d,hd,g⟩
  · have h₁ : Tendsto (fun n : ℕ => log n / (n:ℝ)^r) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp nat
    have h₂ : Tendsto (fun n : ℕ => b / (n:ℝ)^r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hr).comp nat)
    have h₃ : Tendsto (fun n : ℕ => (a * log n + b) / (n:ℝ)^r) atTop (𝓝 0) := by
      simpa only [add_div,mul_div_assoc,mul_zero,zero_add] using (h₁.const_mul a).add h₂
    have small : Tendsto (fun n : ℕ => (D (task A n) : ℝ) / (n:ℝ)^r) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
      · exact Eventually.of_forall fun n => by positivity
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact div_le_div_of_nonneg_right (g n hn) (by positivity)
    exact one_ne_zero (tendsto_nhds_unique h small)
  · have aux := h.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hr')).comp nat)
    rw [mul_zero] at aux
    have small : Tendsto (fun n : ℕ => (D (task A n) : ℝ) / n) atTop (𝓝 0) := by
      refine aux.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (0:ℝ) < n := by exact_mod_cast hn
      simp only [Function.comp_apply,neg_sub,Real.rpow_sub hp,Real.rpow_one]
      have hpow : (n:ℝ)^r ≠ 0 := by positivity
      field_simp
    have cd : (0:ℝ) < c + (d:ℝ) := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds (one_div_pos.mpr cd)))
    let m := N+1
    let n := c+m*d
    have hm : 0 < m := Nat.succ_pos _
    have mn : m ≤ n := (Nat.le_mul_of_pos_right m hd).trans (Nat.le_add_left _ _)
    have a := hN n ((Nat.le_succ _).trans mn)
    have pos : (0:ℝ) < n := Nat.cast_pos.mpr (hm.trans_le mn)
    have b := (div_lt_div_iff₀ pos cd).mp a
    have l : (m : ℝ) ≤ (D (task A n) : ℝ) := Nat.cast_le.mpr (g m)
    have e : (n:ℝ) ≤ m * ((c:ℝ)+d) := by
      have z : n ≤ m * (c+d) := by
        rw [Nat.mul_add]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left c hm) _
      exact_mod_cast z
    linarith [mul_le_mul_of_nonneg_right l cd.le]

end FirstBatch.II.Total

namespace FirstBatch.II
open Filter Topology

/-- The state-type grammar does not restrict the automata under comparison.
Encode any finite state set in a sufficiently large product of bits. -/
theorem Machine.ofFinite {A O Q : Type} [Finite Q] (q : Q) (step : Q → A → Q)
    (out : Q → O) : ∃ M : Machine A O, ∀ w, M.eval w = out (w.foldl step q) := by
  classical
  obtain ⟨T,ht,g⟩ := State.room (Nat.card Q)
  haveI := ht.finite
  letI := Fintype.ofFinite T
  letI := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at g
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := T) (by omega)
  haveI : Nonempty Q := ⟨q⟩
  let d := Function.invFun e
  have de : ∀ s, d (e s) = s := Function.leftInverse_invFun e.injective
  let push := fun t a => e (step (d t) a)
  have fold : ∀ (w : List A) s, w.foldl push (e s) = e (w.foldl step s) := by
    intro w
    induction w with
    | nil => exact fun _ => rfl
    | cons a w ih =>
      intro s
      rw [List.foldl_cons, List.foldl_cons,show push (e s) a = e (step s a) by simp [push,de],ih]
  refine ⟨⟨T,ht,e q,push,out ∘ d⟩,fun w => ?_⟩
  change out (d (w.foldl push (e q))) = _
  rw [fold,de]

/-- §2, directly for a trivalent machine with arbitrary finite state type.
It suffices to assume totality on positive lengths, as in the paper. -/
theorem Total.no_intermediate_any {X Y Q : Type} [Finite X] [Finite Q]
    (q : Q) (step : Q → X × Y → Q) (out : Q → Option Bool)
    (F : (n : ℕ) → Task (Word X n) (Word Y n))
    (reg : ∀ n, 0 < n → ∀ x y b,
      F n x y b ↔ out ((x.val.zip y.val).foldl step q) = some b)
    (total : ∀ n, 0 < n → ∀ x y, ∃ b, F n x y b)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ¬ Tendsto (fun n : ℕ => (D (F n) : ℝ) / (n:ℝ)^r) atTop (𝓝 1) := by
  obtain ⟨M,h⟩ := Machine.ofFinite q step (fun s => (out s).getD false)
  intro g
  apply no_intermediate M hr hr'
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have eq : F n = task M n := by
    funext x y b
    apply propext
    obtain ⟨c,hc⟩ := total n hn x y
    have e := (reg _ hn _ _ _).mp hc
    rw [reg _ hn]
    unfold task row
    rw [h,e]
    simp
  rw [eq]

end FirstBatch.II
