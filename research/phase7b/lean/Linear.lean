import Coverage

/- All sufficiently large binary lengths. The factor 1024 is deliberately slack.
   No logarithms, estimates with asymptotic remainders, or field assumptions. -/
namespace Phase7B
open Classical Phase6B.Eight Phase6B.Frequency Phase6B.Semantic Phase6B.Segments
open Phase6B.Triangle Phase6B.Volume Phase6B.Explicit Phase6B.Boolean Phase6B.Ports
noncomputable section

def den := 1024 * step
def quota (n : Nat) := n / den

theorem den_pos : 0 < den := Nat.mul_pos (by decide) step_pos

theorem quota_pos {n : Nat} (big : den ≤ n) : 1 ≤ quota n :=
  (Nat.le_div_iff_mul_le den_pos).mpr (by simpa)

theorem quota_rate (n : Nat) : 1024 * quota n ≤ n / step := by
  rw [Nat.le_div_iff_mul_le step_pos]
  have a := Nat.div_mul_le_self n den
  rw [quota, Nat.mul_comm 1024,Nat.mul_assoc]
  exact a

set_option exponentiation.threshold 600 in
set_option maxRecDepth 2048 in
theorem weight (n : Nat) (big : den ≤ n) :
    volume n (quota n) * 2^(quota n) ≤ 2^(515*quota n) := by
  let g := quota n
  have hg := quota_pos big
  have jump : n < (g+1)*den :=
    (Nat.div_lt_iff_lt_mul den_pos).mp (Nat.lt_succ_self _)
  have h : n ≤ 2^511 * (2*g) := by
    have c : 2*den ≤ 2^512 := by decide
    exact Nat.le_trans (Nat.le_of_lt jump)
      (calc
        _ ≤ (2*g)*den := Nat.mul_le_mul_right den (by unfold g; omega)
        _ = (2*den)*g := by ac_rfl
        _ ≤ 2^512*g := Nat.mul_le_mul_right _ c
        _ = 2^511*(2*g) := by rw [show (512:Nat)=511+1 from rfl,Nat.pow_succ]; ac_rfl)
  have w := sparse (p:=2^512) (u:=2^511) (k:=512) rfl rfl (by decide) h
  apply Nat.le_trans (Nat.mul_le_mul_right _ w)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold g; omega)

variable {I Q : Type} {X : List (Word I)} {F : Word I → Prop}

theorem linear_coverage {n : Nat} (big : den ≤ n)
    (nd : X.Nodup) (cv : Covers F X (2^(n/step)) (2^(n/step)))
    (ls : List I) (len : ls.length=n) (full : ∀ i, i∈ls)
    (G : Graph I Q) (ok : Reliable G F) (qs : List Q) (all : ∀ q, q∈qs)
    (size : qs.length+quota n ≤ 2^(n/step)) :
    2^(509*quota n) * (select X (Cheap G (quota n))).length ≤ X.length := by
  have h := transfer nd cv ls full (quota n) G ok qs all size
  rw [len] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (515*quota n))
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  have e : 515*quota n + 509*quota n ≤ n/step := by have := quota_rate n; omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e))
    (Nat.le_trans h (Nat.mul_le_mul_right _ (weight n big)))

theorem impossible_all {n : Nat} (big : den ≤ n)
    (nd : X.Nodup) (pos : 0<X.length) (good : ∀ x ∈ X, F x)
    (G : Graph I Q) (cheap : ∀ x, F x → Cheap G (quota n) x)
    (bound : 2^(509*quota n) * (select X (Cheap G (quota n))).length ≤ X.length) :
    False := by
  have sub : X.length ≤ (select X (Cheap G (quota n))).length :=
    list_bound nd (fun x hx => sel_mem.mpr ⟨hx,cheap x (good x hx)⟩)
  have h : 2^1 ≤ 2^(509*quota n) :=
    Nat.pow_le_pow_right (by decide) (by have := quota_pos big; omega)
  have many := Nat.le_trans (Nat.mul_le_mul h sub) bound
  rw [Nat.pow_one] at many
  omega

theorem shift_transfer {n : Nat} (big : den ≤ n) :
    ∃ u p, p < step ∧ lengthN u p=n ∧
    ∀ (Q : Type) (G : Graph (Inputs u p) Q), Reliable G target →
      ∀ qs : List Q, (∀ q, q∈qs) → qs.length + quota n ≤ 2^(n/step) →
        2^(509*quota n) * (select (domain u p) (Cheap G (quota n))).length ≤
            (domain u p).length ∧
        ¬ (∀ x, target x → Cheap G (quota n) x) := by
  have a : 2*step+1 ≤ n := by have := step_pos; unfold den at big; omega
  obtain ⟨u,p,_,hp,len,_,full,_,nd,pos,correct,cap⟩ := all_lengths a
  have cv : Covers target (domain u p) (2^(n/step)) (2^(n/step)) := by
    intro Q G ok qs pool size
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (select_le nd (fun x h => from_full h))) ((cap Q G ok qs pool).1 size)
  refine ⟨u,p,hp,(total_bits u p).symm.trans len,?_⟩
  intro Q G ok qs pool size
  have h := linear_coverage big nd cv _ len full G ok qs pool size
  exact ⟨h,fun cheap => impossible_all big nd pos (fun x hx => (correct x).mp hx) G cheap h⟩

#print axioms weight
#print axioms shift_transfer
end
end Phase7B
