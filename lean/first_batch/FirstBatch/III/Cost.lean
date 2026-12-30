import FirstBatch.III.Path
import FirstBatch.III.Transport

/-! # Admissible costs and their transport minima (equation 1) -/

noncomputable section
namespace FirstBatch.III

structure Cost where
  val : ℕ → ℝ
  zero : val 0 = 0
  one : val 1 = 1
  step : ∀ k, 0 ≤ val (k+1) - val k ∧ val (k+1) - val k ≤ 1

instance : CoeFun Cost fun _ => ℕ → ℝ := ⟨Cost.val⟩

namespace Cost

@[simp] theorem at_zero (c : Cost) : c 0 = 0 := c.zero
@[simp] theorem at_one (c : Cost) : c 1 = 1 := c.one

theorem mono (c : Cost) : Monotone c :=
  monotone_nat_of_le_succ fun k => sub_nonneg.mp (c.step k).1

theorem step_le (c : Cost) {m n : ℕ} (h : m ≤ n + 1) : c m ≤ c n + 1 := by
  have hm := c.mono h
  have hn : c (n+1) - c n ≤ 1 := (c.step n).2
  linarith

theorem nonneg (c : Cost) (k : ℕ) : 0 ≤ c k := by
  simpa using c.mono (Nat.zero_le k)

theorem le_count (c : Cost) (k : ℕ) : c k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (c.step_le le_rfl).trans (add_le_add ih le_rfl)

def exception : Cost where
  val k := if k = 0 then 0 else 1
  zero := rfl
  one := rfl
  step k := by by_cases h : k = 0 <;> simp [h]

def count : Cost where
  val k := k
  zero := by simp
  one := by simp
  step k := by simp

theorem exception_apply (k : ℕ) : exception k = if k = 0 then 0 else 1 := rfl

theorem exception_le (c : Cost) (k : ℕ) : exception k ≤ c k := by
  rw [exception_apply]
  split
  next => exact c.nonneg _
  next h => simpa using c.mono (Nat.one_le_iff_ne_zero.mpr h)

variable {d : ℕ}

def fare (c : Cost) (z : Word d × Word d) : ℝ := c (r z.1 z.2)

theorem fare_nonneg (c : Cost) (z : Word d × Word d) : 0 ≤ c.fare z := c.nonneg _

theorem fare_le (c : Cost) (z : Word d × Word d) : c.fare z ≤ (d : ℝ) :=
  (c.le_count _).trans (by exact_mod_cast (r_le z.1 z.2).trans (Nat.div_le_self d 2))

theorem fare_self (c : Cost) (x : Word d) : c.fare (x,x) = 0 := by simp [fare]

theorem fare_flip (c : Cost) (x y : Word d) (i : Fin d) :
    c.fare (x,flip y i) ≤ c.fare (x,y) + 1 :=
  c.step_le (r_flip ..)

end Cost

variable {d : ℕ}

/-- The value forced by the two arm laws. -/
def F (c : Cost) (p q : Law (Word d)) := transport c.fare p q

abbrev η := @F d Cost.exception
abbrev ρ := @F d Cost.count

theorem eta_le_F (c : Cost) (p q : Law (Word d)) : η p q ≤ F c p q :=
  transport_mono (fun _ => c.exception_le _) p q

theorem F_le_rho (c : Cost) (p q : Law (Word d)) : F c p q ≤ ρ p q :=
  transport_mono (fun _ => c.le_count _) p q

theorem F_nonneg (c : Cost) (p q : Law (Word d)) : 0 ≤ F c p q :=
  transport_nonneg c.fare_nonneg p q

theorem F_le (c : Cost) (p q : Law (Word d)) : F c p q ≤ (d : ℝ) :=
  (transport_le c.fare (show Coupling p q (p.prod q) by simp [Coupling])).trans
    ((p.prod q).mean_le c.fare_le)

theorem F_mix (c : Cost) (p q q' : Law (Word d)) (t : Prob) :
    F c p (q.mix q' t) ≤ (1 - t.val) * F c p q + t.val * F c p q' := by
  simpa only [Law.mix_self] using transport_mix c.fare p p q q' t

theorem F_point (c : Cost) (x y : Word d) : F c (Law.point x) (Law.point y) = c (r x y) := by
  obtain ⟨w, hw, he, _⟩ := optimal c.fare (Law.point x) (Law.point y)
  have h : w.mean c.fare = w.mean (fun _ => c (r x y)) := by
    apply Law.mean_congr
    rintro ⟨u,v⟩ hpos
    have hu : 0 < Law.point x u := hw.fst_pos hpos
    have hv : 0 < Law.point y v := hw.snd_pos hpos
    rw [Law.point_apply] at hu hv
    split at hu <;> split at hv <;> simp_all [Cost.fare]
  exact he.symm.trans (h.trans (w.mean_const _))

theorem F_one (c : Cost) (p q : Law (Word 1)) : F c p q = 0 := by
  obtain ⟨w, _, he, _⟩ := optimal c.fare p q
  have hz : ∀ z : Word 1 × Word 1, c.fare z = 0 := by
    intro z
    have h : r z.1 z.2 = 0 := Nat.eq_zero_of_le_zero (r_le z.1 z.2)
    simp [Cost.fare, h]
  rw [F, ← he, show c.fare = fun _ : Word 1 × Word 1 => 0 from funext hz, Law.mean_const]

/-- Equation (8) before identifying the direction of motion of the column masses. -/
theorem F_sensitivity (c : Cost) (p q q' : Law (Word d)) :
    ∃ f g, Tight c.fare f g ∧ F c p q' - F c p q ≤ q'.mean g - q.mean g := by
  obtain ⟨f, g, ht, he⟩ := strong_dual c.fare_nonneg p q'
  refine ⟨f, g, ht, ?_⟩
  unfold F
  linarith only [he, weak_dual ht.1 p q]

end FirstBatch.III
