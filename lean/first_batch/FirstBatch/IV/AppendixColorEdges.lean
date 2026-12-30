import FirstBatch.IV.AppendixColorLaw
import FirstBatch.IV.CLTCollisionArea

/-! # Appendix C.3. Disjoint rectangle counts and labels at each cell -/

namespace FirstBatch.IV.Poisson.ItemColor
open MeasureTheory ProbabilityTheory Finset ClockGrid Collision
open scoped ENNReal NNReal Classical
noncomputable section

abbrev Edge (n : ℕ) := {e : Cell n × Cell n // e.1 < e.2}

variable {b n : ℕ} {R : ℝ}

def endCell (e : Edge n) (s : Bool) := if s then e.val.1 else e.val.2
def uses (i : Cell n) (e : Edge n) : Prop := e.val.1 = i ∨ e.val.2 = i
def star (i : Cell n) := univ.filter (uses i)
def region (b : ℕ) (R : ℝ) (e : Edge n) : Set Plane := link b R e.val.1 e.val.2

lemma end_mem (e : Edge n) (s : Bool) : uses (endCell e s) e := by
  cases s <;> simp [uses,endCell]

lemma region_measurable (b : ℕ) (R : ℝ) (e : Edge n) :
    MeasurableSet (region b R e) := link_measurable ..

lemma region_triangle (b : ℕ) (R : ℝ) (e : Edge n) :
    region b R e ⊆ triangle (horizon b n) :=
  fun _ h => incident_triangle b R e.val.1 (Set.mem_iUnion.mpr ⟨e.val.2,h⟩)

lemma region_disjoint (b : ℕ) (R : ℝ) :
    Pairwise (fun e f : Edge n => Disjoint (region b R e) (region b R f)) := by
  intro e f h
  refine Set.disjoint_left.mpr fun p he hf => h (Subtype.ext (Prod.ext ?_ ?_))
  · have a := (link_spec he).2.2.1
    have c := (link_spec hf).2.2.1
    rw [min_eq_left (show e.val.1.val ≤ e.val.2.val from e.property.le)] at a
    rw [min_eq_left (show f.val.1.val ≤ f.val.2.val from f.property.le)] at c
    exact Fin.ext (tile_unique a c)
  · have a := (link_spec he).2.2.2
    have c := (link_spec hf).2.2.2
    rw [max_eq_right (show e.val.1.val ≤ e.val.2.val from e.property.le)] at a
    rw [max_eq_right (show f.val.1.val ≤ f.val.2.val from f.property.le)] at c
    exact Fin.ext (tile_unique a c)

lemma incident_union (b : ℕ) (R : ℝ) (i : Cell n) :
    incident b R i = ⋃ e ∈ star i, region b R e := by
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
    rcases lt_or_gt_of_ne ((link_spec hj).1) with h|h
    · let e : Edge n := ⟨(i,j),h⟩
      exact Set.mem_iUnion₂.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,hj⟩
    · let e : Edge n := ⟨(j,i),h⟩
      rw [link_symm] at hj
      exact Set.mem_iUnion₂.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩,hj⟩
  · intro hp
    obtain ⟨e,he,hreg⟩ := Set.mem_iUnion₂.mp hp
    rcases (mem_filter.mp he).2 with hi|hi
    · subst i
      exact Set.mem_iUnion.mpr ⟨e.val.2,hreg⟩
    · subst i
      unfold region at hreg
      rw [link_symm] at hreg
      exact Set.mem_iUnion.mpr ⟨e.val.1,hreg⟩

def stock (b : ℕ) (R : ℝ) (C : Cloud) (e : Edge n) := countIn (region b R e) C

def fan (b : ℕ) (R : ℝ) (C : Cloud) (i : Cell n) : Finset (Label (Edge n)) :=
  (star i).sigma fun e => range (stock b R C e)

lemma fan_filter (b : ℕ) (R : ℝ) (C : Cloud) (i : Cell n) :
    fan b R C i = (labels (stock b R C)).filter fun a => uses i a.1 := by
  ext a
  simp [fan,labels,star,and_comm]

theorem fan_card (b : ℕ) (R : ℝ) (C : Cloud) (i : Cell n) :
    (fan b R C i).card = countIn (incident b R i) C := by
  let A := fun e : Edge n => C.filter (fun p => p ∈ region b R e)
  have he : C.filter (fun p => p ∈ incident b R i) = (star i).biUnion A := by
    ext p
    simp only [mem_filter,incident_union,Set.mem_iUnion,mem_biUnion,A]
    exact ⟨fun ⟨a,e,c,h⟩ => ⟨e,c,a,h⟩,fun ⟨e,c,a,h⟩ => ⟨a,e,c,h⟩⟩
  have hd : Set.PairwiseDisjoint (↑(star i)) A := by
    intro e _ f _ h
    exact Finset.disjoint_left.mpr fun p he hf =>
      Set.disjoint_left.mp (region_disjoint b R h) (mem_filter.mp he).2 (mem_filter.mp hf).2
  rw [fan,card_sigma,countIn,he,card_biUnion hd]
  simp [A,stock,countIn]

def intensity (b : ℕ) (R : ℝ) (e : Edge n) := (volume (region b R e)).toNNReal

lemma area_sum (b : ℕ) (R : ℝ) (i : Cell n) :
    (∑ e ∈ star i, (intensity b R e : ℝ)) = volume.real (incident b R i) := by
  have hd : Set.PairwiseDisjoint (↑(star i) : Set (Edge n)) (region b R) :=
    fun _ _ _ _ h => region_disjoint b R h
  rw [incident_union,measureReal_biUnion_finset hd (fun _ _ => region_measurable ..)
    (fun e _ => ne_top_of_le_ne_top (PPP.area_finite _) (measure_mono (region_triangle b R e)))]
  simp [intensity,Measure.real,ENNReal.coe_toNNReal_eq_toReal]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Cloud}

def loads (A : ℕ → Ω → Cloud) (b n : ℕ) (R : ℝ) (e : Edge n) (ω : Ω) :=
  stock b R (A (horizon b n) ω) e

omit [IsProbabilityMeasure P] in
lemma loads_measurable (h : Process P A volume) (b : ℕ) (R : ℝ) (e : Edge n) :
    Measurable (loads A b n R e) := h.count_measurable (region_measurable ..) (region_triangle ..)

lemma loads_law (h : Process P A volume) (b n : ℕ) (R : ℝ) :
    P.map (fun ω e => loads A b n R e ω) =
      Measure.pi (fun e => poissonMeasure (intensity b R e)) :=
  h.counts_law intensity_volume (region_measurable b R) (region_triangle b R) (region_disjoint b R)

end
end FirstBatch.IV.Poisson.ItemColor
