import FirstBatch.III.Blocks
import FirstBatch.III.Cost

/-! # An extremizing coupling common to all costs

The obstruction is checked against **every** supported control, not just the
displayed pairing. This also permits padding an equal-weight population by
repeating one pure pair without introducing a new control path. -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d a n : ℕ} {T : Type} [Fintype T] [Nonempty T]

structure Construction (d : ℕ) (T : Type) where
  x : T → Word d
  y₀ : T → Word d
  y₁ : T → Word d
  blocked : Word d → ℕ
  small : ∀ y, blocked y ≤ 1
  lower : ∀ i y, blocked y ≤ r (x i) y
  pure : ∀ i, r (x i) (y₀ i) = 0
  exact_one : ∀ i, r (x i) (y₁ i) = blocked (y₁ i)

namespace Construction

variable (A : Construction d T)

def p := (Law.uniform T).map A.x
def q₀ := (Law.uniform T).map A.y₀
def q₁ := (Law.uniform T).map A.y₁
def rate := A.q₁.mean fun y => (A.blocked y : ℝ)

omit [Fintype T] [Nonempty T] in
theorem unblocked (i : T) : A.blocked (A.y₀ i) = 0 :=
  Nat.eq_zero_of_le_zero ((A.lower i _).trans_eq (A.pure i))

omit [Fintype T] [Nonempty T] in
theorem blocked_cost (c : Cost) (y : Word d) : c (A.blocked y) = A.blocked y := by
  have h := A.small y
  rcases show A.blocked y = 0 ∨ A.blocked y = 1 by omega with h | h <;> simp [h]

omit [Fintype T] [Nonempty T] in
theorem lower_F {p : Law (Word d)} (hp : ∀ x, 0 < p x → ∃ i, A.x i = x)
    (c : Cost) (q : Law (Word d)) :
    q.mean (fun y => (A.blocked y : ℝ)) ≤ F c p q := by
  obtain ⟨w, hw, he, _⟩ := optimal c.fare p q
  rw [F, ← he, ← hw.2, Law.mean_map]
  refine w.mean_mono_on ?_
  rintro ⟨x,y⟩ h
  obtain ⟨i,rfl⟩ := hp x (hw.fst_pos h)
  change (A.blocked y : ℝ) ≤ c (r (A.x i) y)
  rw [← A.blocked_cost c]
  exact c.mono (A.lower i y)

theorem upper_zero (c : Cost) : F c A.p A.q₀ ≤ 0 := by
  have h := transport_le c.fare (Coupling.map (Law.uniform T) A.x A.y₀)
  simpa only [Law.mean_map, Cost.fare, A.pure, Cost.at_zero, Law.mean_const] using h

theorem upper_one (c : Cost) : F c A.p A.q₁ ≤ A.rate := by
  have h := transport_le c.fare (Coupling.map (Law.uniform T) A.x A.y₁)
  unfold rate q₁
  simp only [Law.mean_map, Cost.fare, A.exact_one, A.blocked_cost] at h ⊢
  exact h

theorem mean_line (t : Prob) :
    (A.q₀.mix A.q₁ t).mean (fun y => (A.blocked y : ℝ)) = t.val * A.rate := by
  rw [Law.mean_mix, q₀, Law.mean_map]
  simp only [A.unblocked, Nat.cast_zero, Law.mean_const, mul_zero, zero_add, rate]

theorem attain (c : Cost) (t : Prob) :
    F c A.p (A.q₀.mix A.q₁ t) = t.val * A.rate := by
  apply le_antisymm
  · refine (F_mix c A.p A.q₀ A.q₁ t).trans ?_
    have hu := mul_le_mul_of_nonneg_left (A.upper_zero c) (sub_nonneg.mpr t.2.2)
    have hv := mul_le_mul_of_nonneg_left (A.upper_one c) t.2.1
    simpa only [mul_zero, zero_add] using add_le_add hu hv
  · rw [← A.mean_line]
    exact A.lower_F (fun _ h => (Law.uniform T).mem_range_of_map_pos h) c _

/-- The same obstruction still applies after adding known pure copies. -/
theorem padded (i : T) (c : Cost) (s t : Prob) :
    F c ((Law.point (A.x i)).mix A.p s)
      ((Law.point (A.y₀ i)).mix (A.q₀.mix A.q₁ t) s) =
        s.val * (t.val * A.rate) := by
  apply le_antisymm
  · have h := transport_mix c.fare (Law.point (A.x i)) A.p (Law.point (A.y₀ i))
      (A.q₀.mix A.q₁ t) s
    change _ ≤ (1-s.val) * F c (Law.point (A.x i)) (Law.point (A.y₀ i)) +
      s.val * F c A.p (A.q₀.mix A.q₁ t) at h
    rw [F_point, A.pure, Cost.at_zero, mul_zero, zero_add, A.attain] at h
    exact h
  · have hp : ∀ x, 0 < (Law.point (A.x i)).mix A.p s x → ∃ j, A.x j = x := by
      intro x hx
      by_cases h : A.x i = x
      · exact ⟨i,h⟩
      rw [Law.mix_apply, Law.point_apply, if_neg h, mul_zero, zero_add] at hx
      have hx' : 0 < A.p x := by
        apply lt_of_not_ge
        intro hn
        exact (not_le_of_gt hx) (mul_nonpos_of_nonneg_of_nonpos s.2.1 hn)
      exact (Law.uniform T).mem_range_of_map_pos hx'
    have h := A.lower_F hp c ((Law.point (A.y₀ i)).mix (A.q₀.mix A.q₁ t) s)
    rw [Law.mean_mix, Law.mean_point, A.unblocked, Nat.cast_zero, mul_zero, zero_add,
      A.mean_line] at h
    exact h

end Construction

namespace Layout

variable (L : Layout d a n)
variable (C : Finset (Word n)) (k : Word n → Word n)

def control (z : Seed a n) := L.decode (extend 0 z.1) (extend 0 (k z.2))

/-- Treatment paths on the other side whose long block is absent under control. -/
def obstruction (y : Word d) : ℕ :=
  if L.color y = 1 ∧ rest (L.V 1 y) ∉ C then 1 else 0

@[simp] theorem U_control (z : Seed a n) :
    L.U 0 (L.control k z) = extend 0 z.1 :=
  L.U_decode (by simp)

@[simp] theorem V_control (z : Seed a n) :
    L.V 0 (L.control k z) = extend 0 (k z.2) :=
  L.V_decode (by simp)

theorem obstruction_raw (z : Seed a n) :
    L.obstruction C (L.grid (Translation.raw a n) 1 z) = if z.2 ∈ C then 0 else 1 := by
  simp [obstruction, V_grid]

variable (hk : ∀ t, k t ∈ C ∧ Near t (k t) ∧ (k t = t ↔ t ∈ C))

include hk in
theorem obstruction_lower (z : Seed a n) (y : Word d) :
    L.obstruction C y ≤ r (L.control k z) y := by
  unfold obstruction
  split
  next h =>
    have hdist := L.distance (L.control k z) y
    rw [U_control, V_control] at hdist
    have hu : extend 0 z.1 ≠ L.U 1 y := by
      intro he
      have h0 : L.color y = 0 := by rw [color, ← he, parity_extend]
      exact zero_ne_one (h0.symm.trans h.1)
    have hv : extend 0 (k z.2) ≠ L.V 1 y := by
      intro he
      exact h.2 (by rw [← he, rest_extend]; exact (hk _).1)
    have hu' := hammingDist_pos.mpr hu
    have hv' := hammingDist_pos.mpr hv
    omega
  next => exact Nat.zero_le _

include hk in
theorem old_pure (z : Seed a n) :
    r (L.control k z) (L.grid (Translation.raw a n) 0 z) = 0 := by
  have h := L.distance (L.control k z) (L.grid (Translation.raw a n) 0 z)
  rw [U_control, V_control, U_raw_zero, V_grid, hammingDist_self, zero_add,
    show (1:Bit) + 0 = 0+1 by simp, dist_extend_diff (hk z.2).2.1.symm] at h
  omega

include hk in
theorem new_cost (z : Seed a n) :
    r (L.control k z) (L.grid (Translation.raw a n) 1 z) =
      L.obstruction C (L.grid (Translation.raw a n) 1 z) := by
  have h := L.distance (L.control k z) (L.grid (Translation.raw a n) 1 z)
  rw [U_control, V_control, U_raw_one, V_grid, dist_flip, bit_double,
    dist_extend_same (hk z.2).2.1.symm] at h
  simp only [(hk z.2).2.2] at h
  rw [obstruction_raw]
  split_ifs at h ⊢ <;> omega

/-- Construction (10). The control and both treatment paths share the same seed. -/
def construction (hk : ∀ t, k t ∈ C ∧ Near t (k t) ∧ (k t = t ↔ t ∈ C)) :
    Construction d (Seed a n) where
  x := L.control k
  y₀ := L.grid (Translation.raw a n) 0
  y₁ := L.grid (Translation.raw a n) 1
  blocked := L.obstruction C
  small y := by unfold obstruction; split <;> decide
  lower := L.obstruction_lower C k hk
  pure := L.old_pure C k hk
  exact_one := L.new_cost C k hk

theorem construction_rate (hC : C.card = gamma n) :
    (L.construction C k hk).rate = loss n := by
  change ((Law.uniform (Seed a n)).map (L.grid (Translation.raw a n) 1)).mean
    (fun y => (L.obstruction C y : ℝ)) = _
  rw [Law.mean_map, Law.mean_uniform, Fintype.sum_prod_type]
  have he (t : Word n) : ((if t ∈ C then 0 else 1 : ℕ) : ℝ) =
      1 - if t ∈ C then 1 else 0 := by split <;> norm_num
  simp only [obstruction_raw, he, sum_sub_distrib, sum_const, card_univ, card_word,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, ← sum_filter, filter_mem_eq_inter,
    univ_inter, hC, Fintype.card_prod, Nat.cast_mul, loss]
  field_simp
  ring

theorem extremizer :
    ∃ A : Construction d (Seed a n), A.q₀ = L.side 0 ∧ A.q₁ = L.side 1 ∧ A.rate = loss n := by
  obtain ⟨C,hC,hsize⟩ := minimum_dom n
  obtain ⟨k,hk⟩ := select_centers hC
  exact ⟨L.construction C k hk, rfl, rfl, L.construction_rate C k hk hsize⟩

theorem common_control :
    ∃ p : Law (Word d), ∀ c : Cost, ∀ t : Prob,
      F c p ((L.side 0).mix (L.side 1) t) = t.val * loss n := by
  obtain ⟨A,h₀,h₁,hr⟩ := L.extremizer
  refine ⟨A.p, fun c t => ?_⟩
  rw [← h₀, ← h₁, ← hr, A.attain]

end Layout
end FirstBatch.III
