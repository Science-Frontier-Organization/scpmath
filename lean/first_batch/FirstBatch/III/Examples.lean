import FirstBatch.III.Main
import Mathlib.Data.Fin.VecNotation

/-! # Examples of complete-path costs and the dependence on the control law -/

noncomputable section
namespace FirstBatch.III.Examples
open Finset
variable {d n : ℕ}

def half : Prob := ⟨1/2,by norm_num,by norm_num⟩

def two {T : Type} [Fintype T] (x y : T) := (Law.point x).mix (Law.point y) half

theorem mean_two {T : Type} [Fintype T] (x y : T) (f : T → ℝ) :
    (two x y).mean f = (f x + f y)/2 := by
  simp only [two,Law.mean_mix,Law.mean_point,half]
  ring

theorem point_control (c : Cost) (x : Word d) (q : Law (Word d)) :
    F c (Law.point x) q = q.mean fun y => c (r x y) := by
  obtain ⟨w,hw,he,_⟩ := optimal c.fare (Law.point x) q
  rw [F,← he,← hw.2,Law.mean_map]
  apply Law.mean_congr
  rintro ⟨u,v⟩ h
  have hu : 0 < Law.point x u := hw.fst_pos h
  rw [Law.point_apply] at hu
  split at hu
  next hh => rw [hh]; rfl
  next => exact False.elim ((lt_irrefl _) hu)

theorem parity_two (b : Bit) : parityLaw 2 b = two ![b,0] ![b+1,1] := by
  let e : Bit ≃ Word 1 := ⟨fun b _ => b,fun x => x 0,fun _ => rfl,
    fun x => funext fun i => congrArg x (Subsingleton.elim 0 i)⟩
  have h (b t : Bit) : extend b (e t) = ![b+t,t] := by
    funext i
    cases i using Fin.cases with
    | zero => simp [extend,parity,e]
    | succ i =>
      rw [Subsingleton.elim i 0]
      rfl
  apply Law.ext_mean
  intro f
  change ((Law.uniform (Word 1)).map (extend b)).mean f = _
  rw [Law.mean_map,Law.mean_uniform,← Equiv.sum_comp e,bit_sum,h,h,add_zero,mean_two]
  simp

/-- The two rows of the table on page 1. -/
theorem two_decisions :
    table (two (![0,0] : Word 2) ![1,1]) = table (two ![0,1] ![1,0]) ∧
    η (Law.point 0) (two (![0,0] : Word 2) ![1,1]) = 0 ∧
    η (Law.point 0) (two (![0,1] : Word 2) ![1,0]) = 1/2 := by
  have h₀ : parityLaw 2 0 = two ![0,0] ![1,1] := by simpa using parity_two 0
  have h₁ : parityLaw 2 1 = two ![0,1] ![1,0] := by
    rw [parity_two,bit_double]
    apply Law.ext_mean
    intro f
    rw [mean_two,mean_two,add_comm]
  refine ⟨?_,?_,?_⟩
  · rw [← h₀,← h₁]
    exact funext fun i => funext fun x => (parityLaw_table (by decide) 0 i x).trans
      (parityLaw_table (by decide) 1 i x).symm
  · rw [η,point_control,mean_two,show r (0 : Word 2) ![0,0] = 0 by decide,
      show r (0 : Word 2) ![1,1] = 0 by decide]
    norm_num
  · rw [η,point_control,mean_two,show r (0 : Word 2) ![0,1] = 1 by decide,
      show r (0 : Word 2) ![1,0] = 0 by decide]
    norm_num

theorem two_separations :
    η (Law.point 0) (Law.point (![0,1,0,1] : Word 4)) = 1 ∧
    ρ (Law.point 0) (Law.point (![0,1,0,1] : Word 4)) = 2 := by
  rw [η,ρ,F_point,F_point,show r (0 : Word 4) ![0,1,0,1] = 2 by decide]
  exact ⟨rfl,by change (↑(2:ℕ) : ℝ) = _; norm_num⟩

def a : Word 4 := 0
def b : Word 4 := ![0,0,1,0]
def u : Word 4 := ![1,0,0,0]
def v : Word 4 := ![1,1,1,1]

def persists (x y : Word 4) (i : Fin 4) : Prop := x i = y i → ∀ j, i ≤ j → x j = y j

theorem different_checks :
    (∀ x ∈ ({a,b} : Finset _), ∀ y ∈ ({u,v} : Finset _), x 0 ≠ y 0) ∧
    persists a u 1 ∧ persists b v 1 ∧ persists a v 2 ∧ persists b u 2 ∧
    r b u ≠ 0 ∧ r b v ≠ 0 := by
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,persists]
  decide

/-- Testing separate rows of the restriction with different pairings misses
an exceptional half of the population. -/
theorem common_coupling : η (two a b) (two u v) = 1/2 := by
  have hau : r a u = 0 := by decide
  have hbu : r b u ≠ 0 := by decide
  have hbv : r b v ≠ 0 := by decide
  apply le_antisymm
  · have h : Coupling (two a b) (two u v) (two (a,u) (b,v)) := by
      simp [Coupling,two,Law.map_mix]
    refine (transport_le Cost.exception.fare h).trans_eq ?_
    simp [mean_two,Cost.fare,Cost.exception_apply,hau,hbv]
  · let f := fun x : Word 4 => if x = b then (1 : ℝ) else 0
    let g := fun y : Word 4 => if y = u ∨ y = v then (0 : ℝ) else -1
    have hf : Feasible Cost.exception.fare f g := by
      intro x y
      unfold f g
      by_cases h : x = b
      · subst x
        by_cases hy : y = u ∨ y = v
        · rcases hy with rfl | rfl <;> simp [Cost.fare,Cost.exception_apply,hbu,hbv]
        · simpa [hy] using Cost.exception.fare_nonneg (b,y)
      · rw [if_neg h]
        exact le_trans (by split <;> norm_num) (Cost.exception.fare_nonneg _)
    refine le_trans ?_ (weak_dual hf (two a b) (two u v))
    simp [mean_two,f,g,show a ≠ b by decide]

theorem uniform_split (b : Bit) :
    (parityLaw (n+1) b).mix ((parityLaw (n+1) b).map (flipEquiv 0)) half =
      Law.uniform (Word (n+1)) := by
  ext z
  rw [Law.mix_apply,Law.map_equiv,Law.uniform_apply]
  have h := parityLaw_table (Nat.succ_pos n) b 0 z
  unfold table at h
  rw [N_succ,Nat.cast_pow,Nat.cast_ofNat] at h
  change (1-(1:ℝ)/2) * parityLaw (n+1) b z +
    (1:ℝ)/2 * parityLaw (n+1) b (flip z 0) = _
  rw [card_word,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_inv_rev]
  linarith

theorem uniform_parity (c : Cost) (b' : Bit) :
    F c (Law.uniform (Word (n+1))) (parityLaw (n+1) b') = 0 := by
  let q := parityLaw (n+1) b'
  let e := flipEquiv (0 : Fin (n+1))
  have h (y : Word (n+1)) : r (e y) y = 0 := by
    apply (pure_iff_pref ..).mpr
    have hu : pref (0 : Fin (n+1)).succ = unit 0 := by
      funext i
      simp only [pref,unit,Fin.ext_iff,Fin.val_succ,Fin.val_zero,zero_add,Nat.lt_one_iff]
    exact ⟨_,by rw [hu]; exact (flip_self y 0).symm⟩
  have hm := (Coupling.map q id id).mix (Coupling.map q e id) half
  rw [Law.map_id,Law.mix_self,show q.mix (q.map e) half = _ from uniform_split b'] at hm
  apply le_antisymm _ (F_nonneg ..)
  refine (transport_le c.fare hm).trans_eq ?_
  simp [Law.mean_mix,Cost.fare,h]

theorem uniform_segment (c : Cost) (t : Prob) :
    F c (Law.uniform (Word (n+1))) ((parityLaw (n+1) 0).mix (parityLaw (n+1) 1) t) = 0 := by
  apply le_antisymm _ (F_nonneg ..)
  exact (F_mix c _ _ _ t).trans_eq (by simp [uniform_parity])

end FirstBatch.III.Examples
