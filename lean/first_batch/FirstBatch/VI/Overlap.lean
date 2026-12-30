import FirstBatch.VI.Transfer
import FirstBatch.VI.Entropy
import FirstBatch.VI.Linear

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

open Phase6B Phase6B.Semantic Phase6B.Ports Phase6B.Explicit
open Phase6B.Segments Phase6B.Eight Phase6B.Frequency Phase6B.Volume Phase6B.Triangle
open Classical FirstBatch.I FirstBatch.I.Flat

/-! The two deductions in Appendix B. The first uses the entropy
hypothesis of Corollary 17. The second keeps the count of data records
separate from the number of auxiliary positions. -/

def q16 (n : ℕ) := units n / 16

theorem q16_formula (n : ℕ) : q16 n = (n-1)/(16*step) := by
  unfold q16 units
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm step]

theorem gap_div (n d : ℕ) (hd : 0 < d) :
    (n-1)/d ≤ n/d ∧ n/d ≤ (n-1)/d+1 := by
  refine ⟨Nat.div_le_div_right (Nat.sub_le ..),?_⟩
  have h : n/d ≤ (n-1+d)/d := Nat.div_le_div_right (by omega)
  rwa [Nat.add_div_right _ hd] at h

theorem q16_bounds (n : ℕ) :
    quota n ≤ q16 n ∧ q16 n ≤ n/(16*step) ∧ n/(16*step) ≤ q16 n + 1 := by
  have h := gap_div n step step_pos
  have h' := quota_rate n
  refine ⟨?_,?_⟩
  · by_cases z : quota n = 0
    · simp only [z,Nat.zero_le]
    unfold q16 units
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 16)]
    omega
  · rw [q16_formula]
    exact gap_div _ _ (Nat.mul_pos (by decide) step_pos)

theorem kappa_width (u : ℕ) : kappa * width u = u / (16:ℝ) := by
  have h : 0 < (block:ℝ) := by norm_num [block]
  unfold kappa width
  push_cast
  field_simp
  ring

variable {n k : ℕ} {Q : Type} [Finite Q]

theorem cor17_finite (big : den ≤ n) (G : Graph (Fin n) Q)
    (ok : Reliable G (hard n)) (each : ∀ x, hard n x → Cheap G (q16 n) x) :
    2^(n/step) < Nat.card Q ∧ 2^(4*units n) < Nat.card Q := by
  have e : hard n = f n := funext fun x => propext (coincide big x)
  rw [e] at each ok
  refine (Flat.corollary17 (large_enough big) G ok kappa_pos kappa_lt.le entropy_ok).2.2 ?_
  intro x hx
  obtain ⟨t,r,sm⟩ := each x hx
  refine ⟨t,r,?_⟩
  rw [kappa_width]
  have h : rereads (width (units n)) t ≤ cost t := by
    have b : rereads (width (units n)) t =
        ((repeated t).filter fun i => decide (0 < i.val ∧ i.val ≤ width (units n))).length :=
      list_card _ _ ((repeated_nd t).filter _) (by
        intro i
        simp only [List.mem_filter,decide_eq_true_eq,twice,isData,and_comm])
    rw [b]
    exact List.length_filter_le _ _
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp (h.trans sm)

theorem cor17_exclusion : ¬Limited q16 hard := by
  rintro ⟨P,b,eq⟩
  obtain ⟨s,poly,h⟩ := P.family.compile _ b
  change P.family.language=hard at eq
  rw [eq] at h
  obtain ⟨N,big,small⟩ := eventual s poly
  obtain ⟨Q,G,qs,all,size,ok,each⟩ := h N
  obtain ⟨fin,le⟩ := program_bound all
  exact not_le.mpr (cor17_finite big G ok each).1
    (le.trans (size.trans ((Nat.le_add_right ..).trans (small N le_rfl))))

theorem cor17_budget : ¬Limited quota hard ∧ ¬R id (1/((16*step:ℕ):ℝ)) hard := by
  refine ⟨fun h => cor17_exclusion (limited_mono _ _ (fun n => (q16_bounds n).1) _ h),?_⟩
  rw [R,reciprocal]
  intro h
  apply cor17_exclusion
  rw [←add_constant q16 1]
  exact limited_mono _ _ (fun n => (q16_bounds n).2.2) _ h

theorem wide_finite (big : den ≤ n) (G : Graph (Fin n) Q)
    (ok : Reliable G (hard n)) (small : Nat.card Q ≤ 2^(4*units n)) :
    2^(units n) * hitSize G (wide n) ≤ positiveSize n := by
  obtain ⟨_,hp,e⟩ := exact_layout (large_enough big)
  obtain ⟨hu,hk,w⟩ := wide_est big hp e
  obtain ⟨qs,all,eq⟩ := pool Q
  let A := relabel e G
  have cap := count_general (loss:=15*units n) le_rfl (by omega) A (faithful e hp big G ok)
    qs all (eq.symm ▸ small) hk w
  have sub : ∀ x, Cheap A (wide n) x → DataBudget A (wide n) x := by
    rintro x ⟨t,r,b⟩
    exact ⟨t,r,(projection_cost t).trans b⟩
  rw [hits_binary big hp e,pos_binary big,Y_eq_domain (large_enough big) hp e]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show units n ≤ 32*units n-15*units n-13 by omega))
    (select_le (positive_nd ..) sub)).trans cap

#print axioms cor17_budget
#print axioms wide_finite
end
end FirstBatch.VI
