import FirstBatch.IV.Bits

/-! # Joint moments of counts of prescribed sets of occupied boxes

This finite induction handles dependencies between collision events. It
uses a bound on the expected number of patterns after forcing a bounded
number of occupied sites. Neither disjointness of patterns nor a moment
inequality for independent centered random variables is needed.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV
noncomputable section

variable {ι κ : Type*} [DecidableEq ι] (p : Chances ι) {A B : Finset ι}

def allHit (B S : Finset ι) : ℝ := if B ⊆ S then 1 else 0
def forced (U : Finset ι) (i : ι) : ℝ := if i ∈ U then 1 else (p i:ℝ)

lemma forced_nonneg (U : Finset ι) (i : ι) : 0 ≤ forced p U i := by
  unfold forced
  split
  · norm_num
  · exact (p i).property.1

lemma allHit_nonneg (B S : Finset ι) : 0 ≤ allHit B S := by
  unfold allHit
  split <;> norm_num

lemma allHit_union (U B S : Finset ι) :
    allHit (U ∪ B) S = allHit U S * allHit B S := by
  simp only [allHit,union_subset_iff]
  split_ifs <;> simp_all

lemma allHit_singleton (i : ι) (S : Finset ι) : allHit {i} S = hit i S := by
  simp [hit,allHit]

lemma avg_allHit (h : B ⊆ A) :
    (bits p A).avg (allHit B) = ∏ i ∈ B, (p i:ℝ) := by
  have h₁ : (bits p A).avg (allHit B) = (bits p B).avg (allHit B) := by
    rw [← avg_bits_restrict p h]
    simp [allHit, subset_inter_iff]
    rfl
  rw [h₁]
  have h₂ : (bits p B).avg (allHit B) =
      (bits p B).avg (fun S => if S = B then 1 else 0) := by
    apply FiniteLaw.avg_congr
    intro S hS
    have he : B ⊆ S ↔ S = B := ⟨fun h' =>
      Subset.antisymm ((bits_atoms p).mp hS) h', by rintro rfl; simp⟩
    simp [allHit,he]
  rw [h₂]
  simp only [FiniteLaw.avg,bits,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_powerset,Subset.refl,if_true,bitMass]
  exact prod_congr rfl fun i hi => by simp [hi]

lemma prod_union_forced (U B : Finset ι) :
    ∏ i ∈ U ∪ B, (p i:ℝ) =
      (∏ i ∈ U, (p i:ℝ)) * (∏ i ∈ B, forced p U i) := by
  have h : U ∪ B = U ∪ (B \ U) := by
    ext i
    simp
  rw [h, prod_union disjoint_sdiff_self_right]
  congr 1
  rw [show B \ U = B.filter (fun i => i ∉ U) by ext; simp,prod_filter]
  simp [forced]

def patterns (J : Finset κ) (parts : κ → Finset ι) (w : κ → ℝ) (S : Finset ι) :=
  ∑ j ∈ J, w j * allHit (parts j) S

/-- Uniform conditional pattern bounds imply a full raw moment bound. -/
lemma patterns_moment {J : Finset κ} {parts : κ → Finset ι} {w : κ → ℝ}
    {a d : ℕ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hA : ∀ j ∈ J, parts j ⊆ A) (hd : ∀ j ∈ J, (parts j).card ≤ d)
    (h : ∀ U ⊆ A, U.card ≤ a*d →
      ∑ j ∈ J, w j * (∏ i ∈ parts j, forced p U i) ≤ M) :
    (bits p A).avg (fun S => (patterns J parts w S)^a) ≤ M^a := by
  let F := patterns J parts w
  have aux (k : ℕ) (U : Finset ι) (hu : U ⊆ A) (hk : U.card + k*d ≤ a*d) :
      (bits p A).avg (fun S => allHit U S * (F S)^k) ≤
        (∏ i ∈ U, (p i:ℝ)) * M^k := by
    induction k generalizing U with
    | zero => simp [avg_allHit p hu]
    | succ k ih =>
      have he (S) : allHit U S * (F S)^(k+1) =
          ∑ j ∈ J, w j * (allHit (U ∪ parts j) S * (F S)^k) := by
        rw [pow_succ',show F S = ∑ j ∈ J, w j * allHit (parts j) S from rfl]
        rw [sum_mul,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [allHit_union]
        ring
      simp_rw [he]
      rw [FiniteLaw.avg_sum _ J
        (fun j S => w j * (allHit (U ∪ parts j) S * (F S)^k))]
      have hu' : 0 ≤ ∏ i ∈ U, (p i:ℝ) := prod_nonneg fun i _ => (p i).property.1
      calc
        _ ≤ ∑ j ∈ J, w j * ((∏ i ∈ U ∪ parts j, (p i:ℝ)) * M^k) := by
          apply sum_le_sum
          intro j hj
          rw [FiniteLaw.avg_const_mul]
          apply mul_le_mul_of_nonneg_left _ (hw j hj)
          apply ih _ (union_subset hu (hA j hj))
          rw [Nat.succ_mul] at hk
          have hj' := hd j hj
          have hj'' := card_union_le U (parts j)
          omega
        _ = (∏ i ∈ U, (p i:ℝ)) *
              (∑ j ∈ J, w j * (∏ i ∈ parts j, forced p U i)) * M^k := by
          rw [mul_sum,sum_mul]
          apply sum_congr rfl
          intro j _
          rw [prod_union_forced]
          ring
        _ ≤ _ := by
          rw [pow_succ' M, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h U hu (by omega)) hu') (by positivity)
  simpa [allHit,F] using aux a ∅ (empty_subset _) (by simp)

lemma sum_forced_le (A U : Finset ι) :
    ∑ i ∈ A, forced p U i ≤ (∑ i ∈ A, (p i:ℝ)) + U.card := by
  have he : ∑ i ∈ A, hit i U = ((A ∩ U).card : ℝ) := by
    rw [← sum_hit (A := A) (S := A ∩ U) inter_subset_left]
    exact sum_congr rfl fun i hi => by simp [hit, hi]
  calc
    _ ≤ ∑ i ∈ A, ((p i:ℝ) + hit i U) := by
      apply sum_le_sum
      intro i _
      have hi := (p i).property.1
      by_cases h : i ∈ U <;> simp [forced,hit,h,hi]
    _ ≤ _ := by
      rw [sum_add_distrib,he]
      exact add_le_add_left (by exact_mod_cast card_le_card inter_subset_right) _

theorem card_moment (A : Finset ι) (a : ℕ) :
    (bits p A).avg (fun S => (S.card:ℝ)^a) ≤ ((∑ i ∈ A, (p i:ℝ)) + a)^a := by
  have hs : 0 ≤ ∑ i ∈ A, (p i:ℝ) := sum_nonneg fun i _ => (p i).property.1
  have h := patterns_moment p (A := A) (J := A) (parts := fun i => {i}) (w := fun _ => 1)
    (a := a) (d := 1) (M := (∑ i ∈ A, (p i:ℝ)) + a) (by positivity)
    (by simp) (by simp) (by simp)
    (by
      intro U _ hu
      simp only [prod_singleton, one_mul]
      exact (sum_forced_le p A U).trans (add_le_add_left
        (by exact_mod_cast (show U.card ≤ a by simpa using hu)) _))
  apply le_trans _ h
  apply FiniteLaw.avg_mono
  intro S hS
  simp only [patterns,one_mul,allHit_singleton,sum_hit ((bits_atoms p).mp hS),le_refl]

end
end FirstBatch.IV
