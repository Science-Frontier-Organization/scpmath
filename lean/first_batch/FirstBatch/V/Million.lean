import FirstBatch.V.BandPath

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real

variable {w : Path} {H : ℕ}

/-- §9. With T identically one the completed count equals the integer
group budget, regardless of the patience draws. -/
theorem deterministic_count (h : 0 < H) (e : ∀ i, time w i = 1) (m : ℕ) :
    done (cost H) m w = m := by
  have p (i : ℕ) : cost H (w i) = 1 := by
    have g : hit (w i).1.1 (patience H (w i).2) := by
      rw [show (w i).1.1 = 1 from e i]
      exact ⟨Nat.one_pos,patience_pos h _⟩
    simp [cost,billed,g,show (w i).1.1 = 1 from e i,hit,patience_pos h _]
  have s (n : ℕ) : spent (cost H) n w = n := by simp [spent,p]
  rw [(cost_bounds h).done_eq _ (Nat.cast_nonneg _),s,s]
  simp

theorem deterministic_readings (h : 0 < H) (e : ∀ i, time w i = 1) (m : ℕ) (hm : 0 < m) :
    0 ≤ raw H m w ∧ raw H m w ≤ 1 ∧ rawJ H m w = 0 := by
  have p (i : ℕ) : obs H (w i) = outcome (w i).1 := by
    simp [obs,show (w i).1.1 = 1 from e i,hit,patience_pos h _]
  have q (i : ℕ) : proxy H (w i) = 0 := by
    simp [proxy,show (w i).1.1 = 1 from e i,hit,h]
  simp only [raw,rawJ,stopped,avg,deterministic_count h e,spent,p,q,sum_const_zero,
    zero_div,and_true]
  refine ⟨div_nonneg (sum_nonneg fun i _ => (w i).1.2.2.1) (Nat.cast_nonneg _),?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact (sum_le_sum (fun i (_ : i ∈ range m) => (w i).1.2.2.2)).trans_eq (by simp)

theorem million (h : 0 < H) (e : ∀ i, time w i = 1) :
    radius 1000000 (done (cost H) 1000000 w) = 1040000/1000001 ∧
    groupBand H 1000000 w = full := by
  have t : done (cost H) 1000000 w = 1000000 := by
    exact_mod_cast deterministic_count h e 1000000
  have z : √(1000000:ℝ) = 1000 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have d : radius 1000000 (done (cost H) 1000000 w) = 1040000/1000001 := by
    rw [radius,t,z]; norm_num
  have v : 0 ≤ raw H 1000000 w ∧ raw H 1000000 w ≤ 1 ∧ rawJ H 1000000 w = 0 := by
    exact_mod_cast deterministic_readings h e 1000000 (by norm_num)
  refine ⟨d,?_⟩
  have a : raw H 1000000 w - 1040000/1000001 ≤ 0 := by linarith [v.2.1]
  have b : 1 ≤ raw H 1000000 w + rawJ H 1000000 w + 2*(1040000/1000001) := by
    linarith [v.1,v.2.2]
  simp only [groupBand,clip,d,max_eq_left a,min_eq_left b,full,if_pos zero_le_one]

#print axioms million

end
end FirstBatch.V
