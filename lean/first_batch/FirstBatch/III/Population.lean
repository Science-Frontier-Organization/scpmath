import FirstBatch.III.Main
import Mathlib.Data.Fintype.BigOperators

/-! # Equal-weight finite populations and the extremizing family with padding -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d K M : ℕ} {X T : Type} [Fintype X] [Fintype T]

/-- Every cell is a nonnegative integer number of units. -/
def Population (K : ℕ) (p : Law X) : Prop := ∀ x, ∃ m : ℕ, p x * K = m

theorem population_map_uniform [Nonempty T] (f : T → X) :
    Population (Fintype.card T) ((Law.uniform T).map f) := by
  classical
  intro x
  refine ⟨(univ.filter fun i => f i = x).card, ?_⟩
  have ht : (Fintype.card T : ℝ) ≠ 0 := by positivity
  rw [Law.map_apply, sum_mul]
  simp [ite_mul, ht, ← sum_filter]

/-- Equivalence to the literal experiment of recording one path for each of K units. -/
theorem population_iff [NeZero K] (p : Law X) :
    Population K p ↔ ∃ f : Fin K → X, (Law.uniform (Fin K)).map f = p := by
  classical
  constructor
  · intro h
    choose m hm using h
    have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hsum : (∑ x, m x) = K := by
      have he : (∑ x, (m x : ℝ)) = K := by
        simp only [← hm, ← sum_mul, Law.total, one_mul]
      exact_mod_cast he
    let A := Σ x, Fin (m x)
    have ha : Fintype.card A = K := by simp [A, hsum]
    let e := Fintype.equivOfCardEq (show Fintype.card (Fin K) = Fintype.card A by simp [ha])
    refine ⟨fun i => (e i).1, ?_⟩
    ext x
    rw [Law.map_apply]
    simp only [Law.uniform_apply, Fintype.card_fin]
    rw [Equiv.sum_comp e (fun i => if i.1 = x then (K:ℝ)⁻¹ else 0)]
    rw [Fintype.sum_sigma]
    have hu (z : X) : (∑ _ : Fin (m z), if z = x then (K:ℝ)⁻¹ else 0) =
        if z = x then p x else 0 := by
      by_cases hz : z = x
      · subst z
        simp [← hm, mul_assoc, hK]
      · simp [hz]
    simp only [hu, sum_ite_eq', mem_univ, ↓reduceIte]
  · rintro ⟨f,rfl⟩
    simpa using population_map_uniform f

/-- At a fixed report, one nonzero integer step changes the odd count by N units. -/
theorem population_step (hd : 1 ≤ d) {p q : Law (Word d)}
    (hp : Population K p) (hq : Population K q) (he : table p = table q) :
    ∃ j : ℕ, tv p q * K = (j : ℝ) * N d ∧ j ≤ K / N d := by
  let y := unit (⟨0,hd⟩ : Fin d)
  have hy : parity y = 1 := parity_unit _
  obtain ⟨a,ha⟩ := hp y
  obtain ⟨b,hb⟩ := hq y
  let j := (b - (a:ℤ)).natAbs
  have hn : (N d : ℝ) ≠ 0 := by exact_mod_cast (N_pos d).ne'
  have hs := table_shift hd he y
  simp only [parityLaw_apply hd, hy, one_ne_zero, ↓reduceIte, sub_zero] at hs
  have hdelta : ((θ q).val - (θ p).val) * K = ((b:ℝ) - a) * N d := by
    rw [← hb, ← ha, ← sub_mul, hs]
    field_simp
  have hv : tv p q * K = (j : ℝ) * N d := by
    have hz := congrArg abs hdelta
    rw [table_tv hd he, show (j:ℝ) = |(b:ℝ) - a| by simp [j, Int.cast_natAbs]]
    simpa only [abs_mul, Nat.abs_cast] using hz
  refine ⟨j,hv, (Nat.le_div_iff_mul_le (N_pos d)).mpr ?_⟩
  have hbound : (j:ℝ) * N d ≤ K := by
    rw [← hv]
    simpa using mul_le_mul_of_nonneg_right (tv_le_one p q) (Nat.cast_nonneg (α := ℝ) K)
  exact_mod_cast hbound

/-- A fraction of available copies, with the zero-over-zero case interpreted as zero. -/
def share (m k : ℕ) (h : m ≤ k) : Prob :=
  ⟨(m:ℝ) / k, by positivity, by
    by_cases hk : k = 0
    · simp [hk]
    · rw [div_le_iff₀ (by positivity : (0:ℝ) < k), one_mul]
      exact_mod_cast h⟩

@[simp] theorem share_mul (m k : ℕ) (h : m ≤ k) : (share m k h).val * k = (m:ℝ) := by
  by_cases hk : k = 0
  · simp [hk, show m = 0 by omega]
  exact div_mul_cancel₀ _ (by positivity)

private theorem integral_padding {p q : Law X} (hp : Population M p) (hq : Population M q)
    (x : X) (s t : Prob) (a b r : ℕ)
    (ha : s.val * (1 - t.val) * K = (a:ℝ) * M)
    (hb : s.val * t.val * K = (b:ℝ) * M)
    (hr : (1 - s.val) * K = (r:ℝ)) :
    Population K ((Law.point x).mix (p.mix q t) s) := by
  classical
  intro y
  obtain ⟨u,hu⟩ := hp y
  obtain ⟨v,hv⟩ := hq y
  refine ⟨(if x = y then r else 0) + a*u + b*v, ?_⟩
  have h₁ : s.val * (1-t.val) * K * p y = (a:ℝ) * u := by rw [ha, ← hu]; ring
  have h₂ : s.val * t.val * K * q y = (b:ℝ) * v := by rw [hb, ← hv]; ring
  rw [Law.mix_apply, Law.mix_apply, Law.point_apply]
  split <;> push_cast <;> linarith only [h₁,h₂,hr]

def retainedShare (K M : ℕ) : Prob := share (K/M * M) K (Nat.div_mul_le_self K M)

def copyShare {R : ℕ} (j : Fin (R+1)) : Prob := share j.val R (Nat.le_of_lt_succ j.isLt)

theorem copy_mass (j : Fin (K/M+1)) :
    (retainedShare K M).val * (copyShare j).val * K = (j.val : ℝ) * M := by
  unfold retainedShare copyShare
  rw [mul_right_comm, share_mul, Nat.cast_mul, mul_comm _ (M:ℝ), mul_assoc,
    mul_comm _ (Subtype.val _), share_mul, mul_comm]

theorem padded_population {p q : Law X} (hp : Population M p) (hq : Population M q)
    (x : X) (j : Fin (K/M+1)) :
    Population K ((Law.point x).mix (p.mix q (copyShare j)) (retainedShare K M)) := by
  have hs : (retainedShare K M).val * K = ((K/M : ℕ) : ℝ) * M := by
    unfold retainedShare
    rw [share_mul, Nat.cast_mul]
  apply integral_padding hp hq x _ _ (K/M - j.val) j.val (K - K/M * M)
  · rw [Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
    linarith only [hs, copy_mass j]
  · exact copy_mass j
  · rw [Nat.cast_sub (Nat.div_mul_le_self K M), Nat.cast_mul]
    linarith only [hs]

theorem population_family (hd : 1 ≤ d) (hK : 1 ≤ K) :
    ∃ p : Law (Word d), ∃ q : Fin (K / N d + 1) → Law (Word d),
      Population K p ∧ (∀ j, Population K (q j)) ∧ (∀ j, table (q j) = table (q 0)) ∧
      ∀ (c : Cost) (j : Fin (K / N d + 1)),
        F c p (q j) = ((j.val:ℝ) * N d / K) * Λ d := by
  obtain ⟨a,A,hsize,h₀,h₁,hr⟩ := original_construction hd
  let i : Seed a (d/2) := 0
  let s := retainedShare K (N d)
  let z := A.y₀ i
  let q := fun j : Fin (K / N d + 1) => (Law.point z).mix (A.q₀.mix A.q₁ (copyShare j)) s
  have hp : Population (N d) A.p := hsize ▸ population_map_uniform A.x
  have he : Population (N d) A.q₀ := hsize ▸ population_map_uniform A.y₀
  have ho : Population (N d) A.q₁ := hsize ▸ population_map_uniform A.y₁
  refine ⟨(Law.point (A.x i)).mix A.p s, q, ?_, ?_, ?_, ?_⟩
  · simpa only [Law.mix_self] using padded_population hp hp (A.x i) (0 : Fin (K/N d+1))
  · exact fun j => padded_population he ho z j
  · intro j
    have eq (t : Prob) : table (A.q₀.mix A.q₁ t) = fun _ _ => (N d:ℝ)⁻¹ := by
      rw [h₀, h₁, uniform_reports hd]
    have hmix (u : Law (Word d)) (k : Fin d) (x : Word d) :
        table ((Law.point z).mix u s) k x =
          (1-s.val) * table (Law.point z) k x + s.val * table u k x := by
      unfold table
      rw [Law.mix_apply, Law.mix_apply]
      ring
    funext k x
    simp only [q, hmix, eq]
  · intro c j
    change F c _ ((Law.point (A.y₀ i)).mix (A.q₀.mix A.q₁ (copyShare j)) s) = _
    rw [A.padded, hr, ← mul_assoc, ← copy_mass j, mul_div_cancel_right₀ _ (by positivity : (K:ℝ) ≠ 0)]

end FirstBatch.III
