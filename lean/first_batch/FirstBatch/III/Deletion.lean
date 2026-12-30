import FirstBatch.III.Bits
import FirstBatch.III.Finite
import Mathlib.Tactic.LinearCombination

/-! # Deletion tables, their common null space and total variation

A deleted cell is represented by a word with an arbitrary entry in the erased
slot. Both choices label the same cell and have the same reported mass. -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def tv (p q : Law X) : ℝ := (∑ x, |q x - p x|) / 2

theorem tv_nonneg (p q : Law X) : 0 ≤ tv p q := by unfold tv; positivity

theorem tv_comm (p q : Law X) : tv p q = tv q p := by
  unfold tv
  simp only [abs_sub_comm (q _) (p _)]

theorem tv_le_one (p q : Law X) : tv p q ≤ 1 := by
  have h : (∑ x, |q x - p x|) ≤ ∑ x, (q x + p x) := by
    refine sum_le_sum fun i _ => ?_
    exact abs_sub_le_iff.mpr ⟨by linarith [p.nonneg i], by linarith [q.nonneg i]⟩
  rw [sum_add_distrib, Law.total, Law.total] at h
  unfold tv
  linarith

/-- A signed change of mass in a prescribed direction. -/
def Shift (p q u v : Law X) (t : ℝ) : Prop := ∀ x, q x - p x = t * (v x - u x)

theorem Shift.mean {p q u v : Law X} {t : ℝ} (h : Shift p q u v t) (f : X → ℝ) :
    q.mean f - p.mean f = t * (v.mean f - u.mean f) := by
  simp only [Law.mean, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← sub_mul, h, mul_assoc, sub_mul]

theorem Shift.tv_eq {p q u v : Law X} {t : ℝ} (h : Shift p q u v t)
    (hd : ∀ x, u x = 0 ∨ v x = 0) : tv p q = |t| := by
  have he (x) : |q x - p x| = |t| * (u x + v x) := by
    rw [h, abs_mul]
    rcases hd x with hu | hv
    · rw [hu, zero_add, sub_zero, abs_of_nonneg (v.nonneg _)]
    · rw [hv, add_zero, zero_sub, abs_neg, abs_of_nonneg (u.nonneg _)]
  simp only [tv, he, ← mul_sum, sum_add_distrib, Law.total]
  ring

theorem Shift.mix (u v : Law X) (s t : Prob) : Shift (u.mix v s) (u.mix v t) u v (t.val-s.val) := by
  intro x
  rw [Law.mix_apply, Law.mix_apply]
  ring

theorem Shift.from_left (u v : Law X) (t : Prob) : Shift u (u.mix v t) u v t.val := by
  intro x
  rw [Law.mix_apply]
  ring

theorem Shift.map {p q u v : Law X} {t : ℝ} (h : Shift p q u v t) (f : X → Y) :
    Shift (p.map f) (q.map f) (u.map f) (v.map f) t := by
  classical
  intro y
  simpa [Law.mean, Law.map_apply, mul_ite] using h.mean (fun x => if f x = y then 1 else 0)

def table (p : Law (Word d)) (i : Fin d) (x : Word d) : ℝ := p x + p (flip x i)

@[simp] theorem table_flip (p : Law (Word d)) (i : Fin d) (x : Word d) :
    table p i (flip x i) = table p i x := by simp [table, add_comm]

theorem table_iff (p q : Law (Word d)) (i : Fin d) :
    table p i = table q i ↔ ∀ x, q (flip x i) - p (flip x i) = -(q x - p x) := by
  rw [funext_iff]
  exact forall_congr' fun x => by unfold table; constructor <;> intro h <;> linarith

theorem table_mix {p q : Law (Word d)} {i : Fin d} (h : table p i = table q i) (t : Prob) :
    table (p.mix q t) i = table p i := by
  funext x
  have he := congrFun h x
  unfold table at *
  rw [Law.mix_apply, Law.mix_apply]
  linear_combination -t.val * he

theorem word_induction (P : Word d → Prop) (hz : P 0)
    (hs : ∀ x i, P x → P (flip x i)) (x : Word d) : P x := by
  have h : ∀ s : Finset (Fin d), P (∑ i ∈ s, x i • unit i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih =>
      rw [sum_insert hi, add_comm]
      rcases bit_cases (x i) with h | h
      · rw [h, zero_smul, add_zero]
        exact ih
      · rw [h, one_smul]
        exact hs _ _ ih
  simpa only [sum_units] using h univ

/-- Cube connectivity expressed as the sign character of the null space. -/
theorem sign_character {f : Word d → ℝ} (h : ∀ i x, f (flip x i) = -f x) (x : Word d) :
    f x = if parity x = 0 then f 0 else -f 0 := by
  refine word_induction (fun y => f y = if parity y = 0 then f 0 else -f 0) (by simp) ?_ x
  intro y i ih
  rw [h, ih, parity_flip]
  rcases bit_cases (parity y) with hy | hy <;> simp [hy]

/-- Number of paths in each parity class in positive dimension. -/
def N (d : ℕ) : ℕ := 2 ^ (d - 1)

@[simp] theorem N_succ (d : ℕ) : N (d+1) = 2^d := by simp [N]

theorem N_pos (d : ℕ) : 0 < N d := by unfold N; positivity

/-- The auxiliary value in dimension zero is never used in the sharp-loss statements. -/
def parityLaw (d : ℕ) (b : Bit) : Law (Word d) :=
  match d with
  | 0 => Law.point 0
  | k+1 => (Law.uniform (Word k)).map (extend b)

/-- A uniform seed and a bijection onto a color class give its uniform law. -/
theorem uniform_fiber {T : Type} [Fintype T] [Nonempty T] (f : T → X) (P : X → Prop)
    [DecidablePred P] (hi : Function.Injective f) (hf : ∀ t, P (f t))
    (hs : ∀ x, P x → ∃ t, f t = x) (x : X) :
    (Law.uniform T).map f x = if P x then (Fintype.card T : ℝ)⁻¹ else 0 := by
  classical
  rw [Law.map_apply]
  by_cases hx : P x
  · obtain ⟨t,rfl⟩ := hs x hx
    simp [hi.eq_iff, hx]
  · have hne (t) : f t ≠ x := fun he => hx (he ▸ hf t)
    simp [hne, hx]

theorem parityLaw_apply (hd : 0 < d) (b : Bit) (x : Word d) :
    parityLaw d b x = if parity x = b then (N d : ℝ)⁻¹ else 0 := by
  cases d with
  | zero => omega
  | succ d =>
    simpa [parityLaw] using uniform_fiber (@extend d b) (fun x => parity x = b)
      (extend_injective b) (parity_extend b) (fun x h => ⟨_,extend_rest x h⟩) x

theorem parityLaw_disjoint (hd : 0 < d) (x : Word d) :
    parityLaw d 0 x = 0 ∨ parityLaw d 1 x = 0 := by
  rcases bit_cases (parity x) with h | h <;> simp [parityLaw_apply hd, h]

theorem parityLaw_table (hd : 0 < d) (b : Bit) (i : Fin d) (x : Word d) :
    table (parityLaw d b) i x = (N d : ℝ)⁻¹ := by
  unfold table
  rcases bit_cases (parity x) with h | h <;>
    rcases bit_cases b with rfl | rfl <;> simp [parityLaw_apply hd, h]

theorem parityLaw_parity (hd : 0 < d) (b : Bit) :
    (parityLaw d b).map parity = Law.point b := by
  cases d with
  | zero => omega
  | succ d =>
    apply Law.ext_mean
    simp [parityLaw]

def θ (q : Law (Word d)) : Prob :=
  ⟨q.map parity 1, (q.map parity).nonneg 1, (q.map parity).le_one 1⟩

theorem theta_parity_mix (hd : 0 < d) (t : Prob) :
    θ ((parityLaw d 0).mix (parityLaw d 1) t) = t := by
  apply Subtype.ext
  simp [θ, Law.map_mix, Law.mix_apply, parityLaw_parity hd, Law.point_apply]

theorem shift_table {p q : Law (Word d)} {a : ℝ}
    (h : Shift p q (parityLaw d 0) (parityLaw d 1) a) (hd : 0 < d) :
    table p = table q := by
  funext i
  rw [table_iff]
  intro x
  have h0 := parityLaw_table hd 0 i x
  have h1 := parityLaw_table hd 1 i x
  unfold table at h0 h1
  rw [h, h]
  linear_combination a * h1 - a * h0

/-- Equation (7), without choosing an orientation for the sign. -/
theorem table_shift (hd : 0 < d) {p q : Law (Word d)} (h : table p = table q) :
    Shift p q (parityLaw d 0) (parityLaw d 1) ((θ q).val - (θ p).val) := by
  let f := fun x => q x - p x
  have hf (i x) : f (flip x i) = - f x := (table_iff p q i).mp (congrFun h i) x
  let a := -f 0 * (N d : ℝ)
  have hN : (N d : ℝ) ≠ 0 := by exact_mod_cast (N_pos d).ne'
  have hs : Shift p q (parityLaw d 0) (parityLaw d 1) a := by
    intro x
    change f x = _
    rw [sign_character hf, parityLaw_apply hd, parityLaw_apply hd]
    rcases bit_cases (parity x) with h' | h' <;> simp [a, h', mul_assoc, hN]
  have htheta : (θ q).val - (θ p).val = a := by
    simpa [θ, parityLaw_parity hd, Law.point_apply] using hs.map parity 1
  exact htheta.symm ▸ hs

theorem table_tv (hd : 0 < d) {p q : Law (Word d)} (h : table p = table q) :
    tv p q = |(θ q).val - (θ p).val| :=
  (table_shift hd h).tv_eq (parityLaw_disjoint hd)

theorem table_unique (hd : 0 < d) {p q : Law (Word d)} (h : table p = table q)
    (ht : θ p = θ q) : p = q := by
  ext x
  have he := table_shift hd h x
  rw [ht, sub_self, zero_mul, sub_eq_zero] at he
  exact he.symm

end FirstBatch.III
