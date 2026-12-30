import FirstBatch.II.Sphere
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The complete conflict graph example of §5.1. -/

namespace FirstBatch.II
open Finset
noncomputable section

variable {n b : ℕ}

def identify (n : ℕ) : Task (Bits n) (Bits n × Bits n) :=
  fun x p a => p.1 ≠ p.2 ∧ x = if a then p.2 else p.1

theorem identify_complete {x y : Bits n} (h : x ≠ y) : Conflict (identify n) x y :=
  ⟨(x,y),false,true,⟨h,rfl⟩,⟨h,rfl⟩,by decide⟩

theorem identify_messages (n : ℕ) : D (identify n) = n := by
  have c : Clique (identify n) (Bits n) := ⟨id,fun _ _ h => identify_complete h⟩
  apply minCost.eq (P := Deterministic (identify n))
  · apply Exact.send_all _ (by simp)
    rintro x ⟨u,v⟩ (_ | _) (_ | _) ⟨g,h⟩ ⟨_,e⟩ <;> simp_all
  · intro b h
    have g := clique_le_coloring c (coloring_iff.mpr h)
    rw [card_bits,card_bits] at g
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp g

def parity : {n : ℕ} → Bits n → Bits n → Bool
  | 0, _, _ => false
  | n+1, z, x => (z 0 && x 0) ^^ parity (n := n) (z ∘ Fin.succ) (x ∘ Fin.succ)

def toggleBit (i : Fin n) (z : Bits n) : Bits n :=
  fun j => z j ^^ decide (j = i)

def toggleEquiv (i : Fin n) : Bits n ≃ Bits n where
  toFun := toggleBit i
  invFun := toggleBit i
  left_inv := fun z => by funext j; simp [toggleBit,Bool.xor_assoc]
  right_inv := fun z => by funext j; simp [toggleBit,Bool.xor_assoc]

theorem toggle_parity (i : Fin n) (z x : Bits n) :
    parity (toggleBit i z) x = (parity z x ^^ x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have eq : toggleBit 0 z ∘ Fin.succ = z ∘ Fin.succ := by
        funext k; simp [toggleBit]
      rw [parity,parity,eq]
      have first : toggleBit 0 z 0 = !z 0 := by simp [toggleBit]
      rw [first]
      cases z 0 <;> cases x 0 <;> cases parity (z ∘ Fin.succ) (x ∘ Fin.succ) <;> rfl
    · have eq : toggleBit j.succ z ∘ Fin.succ = toggleBit j (z ∘ Fin.succ) := by
        funext k; simp [toggleBit]
      have first : toggleBit j.succ z 0 = z 0 := by simp [toggleBit,(Fin.succ_ne_zero j).symm]
      rw [parity,parity,eq,first,ih,Bool.xor_assoc]
      rfl

def hit (x y z : Bits n) : ℝ := if parity z x = parity z y then 1 else 0

theorem parity_half (x y : Bits n) (ne : x ≠ y) :
    ∑ z, hit x y z = (Fintype.card (Bits n) : ℝ) / 2 := by
  have h : ∃ i, x i ≠ y i := by
    by_contra g
    exact ne (funext fun i => Classical.byContradiction (fun a => g ⟨i,a⟩))
  obtain ⟨i,g⟩ := h
  have pair : ∀ z, hit x y z + hit x y (toggleEquiv i z) = 1 := by
    intro z
    simp only [hit,toggleEquiv,Equiv.coe_fn_mk,toggle_parity]
    cases h₁ : x i <;> cases h₂ : y i <;> cases parity z x <;> cases parity z y <;> simp_all
  have reindex := Fintype.sum_equiv (toggleEquiv i) (fun z => hit x y (toggleEquiv i z))
    (hit x y) (fun _ => rfl)
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun z _ => pair z)
  rw [sum_add_distrib,reindex,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  linarith

def hash (z : Fin b → Bits n) (x : Bits n) : Bits b := fun i => parity (z i) x

theorem hash_collision (z : Fin b → Bits n) (x y : Bits n) :
    (if hash z x = hash z y then (1:ℝ) else 0) = ∏ i, hit x y (z i) := by
  by_cases e : hash z x = hash z y
  · rw [if_pos e]
    symm
    exact prod_eq_one (fun i _ => if_pos (congrFun e i))
  · rw [if_neg e]
    have h : ∃ i, hash z x i ≠ hash z y i := by
      by_contra h
      exact e (funext fun i => Classical.byContradiction (fun a => h ⟨i,a⟩))
    obtain ⟨i,g⟩ := h
    exact (prod_eq_zero (mem_univ i) (if_neg g)).symm

def checks (n b : ℕ) : Law (Fin b → Bits n) := Law.onSet univ univ_nonempty

theorem collision_probability (x y : Bits n) (ne : x ≠ y) (b : ℕ) :
    (checks n b).mean (fun z => if hash z x = hash z y then 1 else 0) = ((2:ℝ)^b)⁻¹ := by
  unfold checks
  rw [Law.onSet_mean]
  simp only [hash_collision,card_univ,Fintype.card_fun,Fintype.card_fin]
  have h := Fintype.prod_sum (fun (_ : Fin b) z => hit x y z)
  simp only [parity_half x y ne,prod_const,card_univ,Fintype.card_fin] at h
  rw [← h,div_pow,Nat.cast_pow]
  have hp : (Fintype.card (Bits n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem identify_random (n b : ℕ) : Random .pub ((2:ℝ)^b)⁻¹ (identify n) b := by
  let a := fun (z : Fin b → Bits n) x => Law.pure (hash z x)
  let d := fun (z : Fin b → Bits n) m (p : Bits n × Bits n) => if hash z p.1 = m then false else true
  refine ⟨Fin b → Bits n,inferInstance,checks n b,a,d,(fun h => by cases h),?_⟩
  rintro x ⟨u,v⟩ c ⟨hne,hx⟩
  subst x
  cases c with
  | false =>
    simp [a,d]
  | true =>
    rw [← collision_probability u v hne b]
    apply Law.mono
    intro z
    by_cases hz : hash z u = hash z v <;> simp [a,d,err,hz]

end
end FirstBatch.II
