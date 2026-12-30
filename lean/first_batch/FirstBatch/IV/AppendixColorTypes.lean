import FirstBatch.IV.AppendixColorEdges

/-! # Appendix C.3. Joint Poisson laws with a fixed endpoint type per colour -/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset ClockGrid Collision
open scoped ENNReal NNReal Classical
noncomputable section

variable {b n k : ℕ} {R : ℝ}

def bin (s : Bool) (e : Edge n) (t : Bool) := (t,endCell e s)
def size (b : ℕ) (R : ℝ) (s t : Bool) (i : Cell n) :=
  rate (intensity b R) (bin s) (t,i)

def bound (b : ℕ) (R : ℝ) (i : Cell n) :=
  coeff b * (R+1) / Real.sqrt ((i.val:ℝ)+1)

lemma size_le (hb : 0 < b) (hR : 0 ≤ R) (s t : Bool) (i : Cell n) :
    (size b R s t i:ℝ) ≤ bound b R i := by
  refine le_trans ?_ (area_bound hb hR (i := i) (Set.Subset.refl _))
  rw [← area_sum,size,rate,NNReal.coe_sum,star,sum_filter]
  apply sum_le_sum
  intro e _
  have h : 0 ≤ (intensity b R e:ℝ) := NNReal.coe_nonneg _
  have hu : i = endCell e s → uses i e := fun ei => ei.symm ▸ end_mem e s
  cases t <;> simp [bin] <;> split_ifs <;> first | tauto | norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud}

def endpoints (A : ℕ → Ω → Cloud) (b : ℕ) (R : ℝ) (s t : Bool) (i : Cell n) :=
  paint (loads A b n R) (bin s) (t,i)

omit [IsProbabilityMeasure P] in
lemma endpoints_measurable (h : Process P A volume) (b : ℕ) (R : ℝ) (s t : Bool) (i : Cell n) :
    Measurable (endpoints A b R s t i) :=
  paint_measurable (loads_measurable h b R) _ _

theorem equationC8 (h : Process P A volume) (hb : 0 < b) (hR : 0 ≤ R)
    (s t : Bool) (i : Cell n) :
    (P.prod (marks (Edge n))).map (endpoints A b R s t i) = poissonMeasure (size b R s t i) ∧
    (size b R s t i:ℝ) ≤ bound b R i :=
  ⟨paint_law (loads_measurable h b R) (loads_law h b n R) (bin s) (t,i),
    size_le hb hR s t i⟩

omit [MeasurableSpace Ω] in
lemma assigned (A : ℕ → Ω → Cloud) (b n : ℕ) (R : ℝ) (s : Bool → Bool) :
    (fun j : Bool × Cell n => endpoints A b R (s j.1) j.1 j.2) =
      paint (loads A b n R) (fun e t => (t,endCell e (s t))) := by
  funext j z
  apply sum_congr rfl
  intro a _
  have ht : (j.1,j.2) = bin (s j.1) a.1 (z.2 a) ↔ j = (z.2 a, endCell a.1 (s (z.2 a))) := by
    rcases j with ⟨t,i⟩
    simp only [bin,Prod.mk.injEq]
    exact and_congr_right fun he => by rw [he]
  split_ifs <;> tauto

/-- For a fixed choice of left/right endpoint type for red and blue,
all counts are independent, both across colours and across cells. -/
theorem type_independent (h : Process P A volume) (b n : ℕ) (R : ℝ) (s : Bool → Bool) :
    iIndepFun (fun j : Bool × Cell n => endpoints A b R (s j.1) j.1 j.2)
      (P.prod (marks (Edge n))) := by
  rw [assigned]
  exact paint_indep (loads_measurable h b R) (loads_law h b n R) _

theorem equationC10 (h : Process P A volume) (hb : 0 < b) (hR : 0 ≤ R)
    (s t : Bool) (i : Cell n) (hk : 0 < k) :
    let V := P.prod (marks (Edge n))
    let Z := fun z => (endpoints A b R s true i z:ℝ) * (endpoints A b R t false i z:ℝ)
    Integrable (fun z => (Z z)^k) V ∧
    (∫ z, (Z z)^k ∂V) ≤ PPP.productConst k * (bound b R i)^2 * (1+bound b R i)^(2*k-2) := by
  have a := equationC8 h hb hR s true i
  have c := equationC8 h hb hR t false i
  have g := (type_independent h b n R (fun d => if d then s else t)).indepFun
    (show (true,i) ≠ (false,i) by simp)
  exact PPP.poisson_product_bound (endpoints_measurable h ..) (endpoints_measurable h ..)
    a.1 c.1 g a.2 c.2 hk

end
end FirstBatch.IV.Poisson.ItemColor
