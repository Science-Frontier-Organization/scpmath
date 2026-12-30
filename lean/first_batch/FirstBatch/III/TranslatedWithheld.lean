import FirstBatch.III.Translated
import FirstBatch.III.Marginals

/-!
# The even-control witness in §5.2

Fix any non-final position in advance. Sample the control prefix uniformly
among the even strings, complement the whole path and then flip the chosen
position. This choice of parity works also for even path lengths.
-/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d k m : ℕ}

namespace Withheld.Even
variable (j : Fin (k+1))

def full (d : ℕ) : Word d := fun _ => 1

def x (t : Word k) := append (extend 0 t) 0

def y₀ (t : Word k) := append (extend 0 t + full (k+1)) 1

def y₁ (j : Fin (k+1)) (t : Word k) := flip (y₀ t) j.castSucc

theorem complement (t : Word k) : y₀ t = x t + pref (Fin.last (k+1+1)) := by
  have one : pref (Fin.last (k+1+1)) = append (full (k+1)) 1 := by
    funext i
    cases i using Fin.lastCases <;> simp [full]
  rw [one,x,append_add,zero_add]
  rfl

theorem outcomes (t : Word k) : x t (Fin.last (k+1)) = 0 ∧
    y₀ t (Fin.last (k+1)) = 1 ∧ y₁ j t (Fin.last (k+1)) = 1 := by
  simp [x,y₀,y₁,flip_append]

def forced (y : Word (k+1+1)) : ℕ :=
  if y (Fin.last (k+1)) = 1 ∧ parity (Fin.init y) ≠ parity (full (k+1)) then 1 else 0

@[simp] theorem forced_old (t : Word k) : forced (y₀ t) = 0 := by
  simp [forced,y₀,append,parity_add]

@[simp] theorem forced_new (t : Word k) : forced (y₁ j t) = 1 := by
  rw [y₁,y₀,flip_append]
  simp [forced,append,parity_add]

theorem no_other_partner (t : Word k) (y : Word (k+1+1))
    (h : r (x t) y = 0) (hl : y (Fin.last (k+1)) = 1) : y = y₀ t := by
  obtain ⟨i,rfl⟩ := (pure_iff_pref ..).mp h
  rw [complement]
  by_cases he : i = Fin.last (k+1+1)
  · rw [he]
  have hle : ¬ k+1 < i.val := by
    have := Fin.lt_last_iff_ne_last.mpr he
    simp only [Fin.lt_def,Fin.val_last] at this
    omega
  simp [x,pref,hle] at hl

theorem lower (t : Word k) (y : Word (k+1+1)) : forced y ≤ r (x t) y := by
  by_cases hr : r (x t) y = 0
  · by_cases hl : y (Fin.last (k+1)) = 1
    · rw [no_other_partner t y hr hl,forced_old]
      exact Nat.zero_le _
    simp [forced,hl]
  unfold forced
  split <;> omega

theorem pure (t : Word k) : r (x t) (y₀ t) = 0 :=
  (pure_iff_pref ..).mpr ⟨Fin.last _,complement t⟩

theorem new_cost (t : Word k) : r (x t) (y₁ j t) = 1 := by
  have h := lower t (y₁ j t)
  rw [forced_new] at h
  exact le_antisymm (by simpa only [pure,zero_add] using r_flip (x t) (y₀ t) j.castSucc) h

def construction (j : Fin (k+1)) : Construction (k+1+1) (Word k) where
  x := x
  y₀ := y₀
  y₁ := y₁ j
  blocked := forced
  small y := by unfold forced; split <;> decide
  lower := lower
  pure := pure
  exact_one t := (new_cost j t).trans (forced_new j t).symm

theorem control_law :
    (construction j).p = (parityLaw (k+1) 0).map (fun u => append u 0) := by
  simp only [construction,Construction.p,parityLaw,Law.map_map]
  rfl

theorem old_law :
    (construction j).q₀ = (parityLaw (k+1) (parity (full (k+1)))).map (fun u => append u 1) := by
  have he := translated_parity (Nat.succ_pos k) (full (k+1)) 0
  rw [zero_add] at he
  rw [← he]
  simp only [construction,Construction.q₀,Law.translated,parityLaw,Law.map_map]
  rfl

theorem new_law :
    (construction j).q₁ =
      (parityLaw (k+1) (parity (full (k+1))+1)).map (fun u => append u 1) := by
  have he := translated_parity (Nat.succ_pos k) (unit j) (parity (full (k+1)))
  rw [parity_unit] at he
  have hj := translated_parity (Nat.succ_pos k) (full (k+1)) 0
  rw [zero_add] at hj
  rw [← he,← hj]
  simp only [construction,Construction.q₁,Law.translated,parityLaw,Law.map_map]
  congr 1
  funext t
  rw [y₁,y₀,flip_append]
  rfl

theorem same :
    retained (construction j).q₀ = retained (construction j).q₁ := by
  rw [old_law,new_law]
  funext i
  let l : Fin (k+1) := ⟨i.val.val, by have := i.2; omega⟩
  have hl : i.val = l.castSucc := Fin.ext rfl
  unfold retained
  rw [hl]
  apply table_map (i := l)
  · funext y
    rw [parityLaw_table (by omega), parityLaw_table (by omega)]
  · exact fun u => (flip_append 1 u l).symm

theorem disjoint (y : Word (k+1+1)) :
    (construction j).q₀ y = 0 ∨ (construction j).q₁ y = 0 := by
  by_contra! h
  obtain ⟨u,hu⟩ := (Law.uniform (Word k)).mem_range_of_map_pos
    (f := y₀) (lt_of_le_of_ne ((construction j).q₀.nonneg y) h.1.symm)
  obtain ⟨v,hv⟩ := (Law.uniform (Word k)).mem_range_of_map_pos
    (f := y₁ j) (lt_of_le_of_ne ((construction j).q₁.nonneg y) h.2.symm)
  have hh := congrArg forced (hu.trans hv.symm)
  simp at hh

theorem full_rate : (construction j).rate = 1 := by
  simp [construction,Construction.rate,Construction.q₁]

theorem witness :
    let A := construction j
    A.p = (parityLaw (k+1) 0).map (fun u => append u 0) ∧
    (∀ t, A.y₀ t = A.x t + pref (Fin.last (k+1+1)) ∧
      A.y₁ t = flip (A.y₀ t) j.castSucc ∧ r (A.x t) (A.y₀ t) = 0 ∧
      r (A.x t) (A.y₁ t) = 1 ∧ ∀ u, r (A.x u) (A.y₁ t) ≠ 0) ∧
    ∀ τ : Prob, prefixDeletions A.q₀ = prefixDeletions (A.q₀.mix A.q₁ τ) ∧
      tv A.q₀ (A.q₀.mix A.q₁ τ) = τ.val ∧
      ∀ c : Cost, F c A.p (A.q₀.mix A.q₁ τ) = τ.val := by
  intro A
  refine ⟨control_law j, fun t => ⟨complement t,rfl,pure t,new_cost j t,?_⟩,
    fun τ => ⟨?_,?_,?_⟩⟩
  · intro u
    have h := lower u (y₁ j t)
    rw [forced_new] at h
    exact Nat.ne_of_gt h
  · funext i
    exact (deletion_iff _ _ i.val).mpr (table_mix (congrFun (same j) i) τ).symm
  · exact ((Shift.from_left _ _ τ).tv_eq (disjoint j)).trans (abs_of_nonneg τ.2.1)
  · intro c
    rw [A.attain,full_rate,mul_one]

end Withheld.Even
end FirstBatch.III
