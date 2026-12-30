import FirstBatch.III.Main

/-! # Withholding a single deletion table (section 5.2) -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d k : ℕ}

private theorem flip_sum (i : Fin d) (f : Word d → ℝ) :
    ∑ y, f (flip y i) = ∑ y, f y := Equiv.sum_comp (flipEquiv i) f

/-- Relabeling the movable bit along a map that intertwines flips. -/
theorem table_map {p q : Law (Word d)} {i : Fin d} {j : Fin k}
    (h : table p i = table q i) (f : Word d → Word k)
    (hf : ∀ x, f (flip x i) = flip (f x) j) :
    table (p.map f) j = table (q.map f) j := by
  funext y
  have he (u : Law (Word d)) :
      table (u.map f) j y = ∑ x, if f x = y then table u i x else 0 := by
    unfold table
    rw [Law.map_apply, Law.map_apply, ← flip_sum i (fun x => if f x = flip y j then u x else 0),
      ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [hf, show flip (f x) j = flip y j ↔ f x = y from (flipEquiv j).injective.eq_iff]
    split <;> simp
  rw [he, he, h]

/-- Dual form of moving only the excess mass within a deleted cell. -/
theorem single_mean {p q : Law (Word d)} {i : Fin d} (h : table p i = table q i)
    (g : Word d → ℝ) (hg : ∀ y, |g y - g (flip y i)| ≤ 1) :
    q.mean g - p.mean g ≤ tv p q := by
  let f := fun y => (q y - p y) * g y
  have hb : (∑ y, f y) + (∑ y, f (flip y i)) ≤ ∑ y, |q y - p y| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    unfold f
    rw [(table_iff _ _ i).mp h y, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hg y) (abs_nonneg (q y - p y)))
  rw [flip_sum] at hb
  simp only [f, sub_mul, sum_sub_distrib] at hb
  unfold Law.mean tv
  linarith

theorem one_table_upper (c : Cost) (p : Law (Word d)) {q q' : Law (Word d)}
    {i : Fin d} (h : table q i = table q' i) : |F c p q' - F c p q| ≤ tv q q' := by
  have hu (u v : Law (Word d)) (h' : table u i = table v i) :
      F c p v - F c p u ≤ tv u v := by
    obtain ⟨f,g,ht,hh⟩ := F_sensitivity c p u v
    refine hh.trans (single_mean h' g ?_)
    have hstep (y) : g (flip y i) ≤ g y + 1 := by
      obtain ⟨x,hx⟩ := ht.2 y
      linarith only [ht.1 x (flip y i), hx, c.fare_flip x y i]
    intro y
    have hr := hstep (flip y i)
    rw [flip_self] at hr
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith [hstep y]⟩
  exact abs_sub_le_iff.mpr ⟨hu _ _ h, (hu _ _ h.symm).trans_eq (tv_comm ..)⟩

/-- Keep precisely the deletions of non-final coordinates. -/
def retained (p : Law (Word d)) (i : {j : Fin d // j.val + 1 < d}) := table p i.val

namespace Withheld

/-- Prefixes have length `k+1`. Controls are the complements of the old
treatment paths. The two treatment arms differ only in the first bit. -/
def path (b : Bit) (t : Word k) := append (extend b t) 1
def control (t : Word k) := path 0 t + pref (Fin.last (k+1+1))

def blocked (y : Word (k+1+1)) : ℕ :=
  if y (Fin.last (k+1)) = 1 ∧ parity (Fin.init y) = 1 then 1 else 0

@[simp] theorem blocked_zero (t : Word k) : blocked (path 0 t) = 0 := by
  simp [blocked, path, append]

@[simp] theorem blocked_one (t : Word k) : blocked (path 1 t) = 1 := by
  simp [blocked, path, append]

theorem pure (t : Word k) : r (control t) (path 0 t) = 0 :=
  (pure_iff_pref ..).mpr ⟨Fin.last _, by rw [control, word_twice]⟩

theorem lower (t : Word k) (y : Word (k+1+1)) : blocked y ≤ r (control t) y := by
  by_cases hr : r (control t) y = 0
  · obtain ⟨i,rfl⟩ := (pure_iff_pref ..).mp hr
    have hlast : control t (Fin.last (k+1)) = 0 := by
      simp [control,path]
    by_cases he : i = Fin.last (k+1+1)
    · rw [he, control, word_twice, blocked_zero]
      exact Nat.zero_le _
    have hle : ¬ k+1 < i.val := by
      have := (Fin.lt_last_iff_ne_last.mpr he)
      simp only [Fin.lt_def, Fin.val_last] at this
      omega
    have he' : (control t + pref i) (Fin.last (k+1)) = 0 := by
      simp [hlast, pref, hle]
    unfold blocked
    simp [he']
  · unfold blocked
    split <;> omega

theorem moved (t : Word k) :
    path 1 t = flip (path 0 t) (0 : Fin (k+1)).castSucc := by
  rw [path, path, flip_append, flip_extend_zero, zero_add]

def construction (k : ℕ) : Construction (k+1+1) (Word k) where
  x := control
  y₀ := path 0
  y₁ := path 1
  blocked := blocked
  small y := by unfold blocked; split <;> decide
  lower := lower
  pure := pure
  exact_one t := by
    apply le_antisymm _ (lower ..)
    rw [blocked_one, moved]
    simpa only [pure, zero_add] using r_flip (control t) (path 0 t)
      (0 : Fin (k+1)).castSucc

@[simp] theorem full_rate (k : ℕ) : (construction k).rate = 1 := by
  simp [construction, Construction.rate, Construction.q₁]

theorem disjoint (y : Word (k+1+1)) :
    (construction k).q₀ y = 0 ∨ (construction k).q₁ y = 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ := (Law.uniform (Word k)).mem_range_of_map_pos
    (f := path 0) (lt_of_le_of_ne ((construction k).q₀.nonneg y) h.1.symm)
  obtain ⟨j,hj⟩ := (Law.uniform (Word k)).mem_range_of_map_pos
    (f := path 1) (lt_of_le_of_ne ((construction k).q₁.nonneg y) h.2.symm)
  have hh := congrArg blocked (hi.trans hj.symm)
  simp at hh

theorem identical (k : ℕ) :
    retained (construction k).q₀ = retained (construction k).q₁ := by
  funext i
  let j : Fin (k+1) := ⟨i.val.val, by have := i.2; omega⟩
  have hj : i.val = j.castSucc := Fin.ext rfl
  have hp : table (parityLaw (k+1) 0) j = table (parityLaw (k+1) 1) j := by
    funext x
    rw [parityLaw_table (by omega), parityLaw_table (by omega)]
  have he := table_map (j := j.castSucc) hp (fun x => append x 1)
    (fun x => (flip_append 1 x j).symm)
  simp only [parityLaw, Law.map_map] at he
  unfold retained
  rw [hj]
  exact he

theorem identical_mix (k : ℕ) (τ : Prob) :
    retained (construction k).q₀ = retained ((construction k).q₀.mix (construction k).q₁ τ) := by
  funext i
  exact (table_mix (congrFun (identical k) i) τ).symm

end Withheld

/-- Proposition 5. A single omitted table increases the sharp loss to the full TV. -/
theorem proposition5 (hd : 2 ≤ d) (c : Cost) (τ : Prob) :
    IsGreatest (gaps (@retained d) c τ) τ.val := by
  constructor
  · match d with
    | 0 | 1 => omega
    | k+1+1 =>
      let A := Withheld.construction k
      refine ⟨A.p,A.q₀,A.q₀.mix A.q₁ τ, Withheld.identical_mix k τ, ?_, ?_⟩
      · exact ((Shift.from_left _ _ τ).tv_eq Withheld.disjoint).trans (abs_of_nonneg τ.2.1)
      · have hz : F c A.p A.q₀ = 0 := by simpa using A.attain c 0
        rw [A.attain, hz, sub_zero, Withheld.full_rate, mul_one, abs_of_nonneg τ.2.1]
  · rintro _ ⟨p,q,q',he,ht,rfl⟩
    let j : {i : Fin d // i.val+1 < d} := ⟨⟨0,by omega⟩, by simp; omega⟩
    exact (one_table_upper c p (i := j.val) (congrFun he j)).trans_eq ht

end FirstBatch.III
