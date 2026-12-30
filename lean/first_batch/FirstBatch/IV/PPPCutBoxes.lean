import FirstBatch.IV.PPPCutTiles
import Mathlib.MeasureTheory.Function.Floor

/-! # Equation (3.10). Partitioning the crossing points into finite boxes -/

namespace FirstBatch.IV.Poisson.Cut
open MeasureTheory Finset Real AddOne
open scoped Classical ENNReal
noncomputable section

abbrev Index := ℕ × ℕ
def bins (s u t : ℝ) := range (⌊u-s⌋₊+1) ×ˢ range (⌊t-u⌋₊+1)
def index (u : ℝ) (z : Plane) : Index := (⌊u-z.1⌋₊,⌊z.2-u⌋₊)
def box (s u t : ℝ) (k : Index) := {z ∈ crossing s u t | index u z = k}
def Nij (s u t : ℝ) (C : Cloud) (k : Index) := countIn (box s u t k) C
def term (s u t : ℝ) (C : Cloud) (k : Index) :=
  (Nij s u t C k : ℝ) * discount (Aij u C k.1 k.2)

variable {s u t : ℝ} {C : Cloud} {z : Plane} {k : Index} {N : ℕ}

lemma index_mem (hz : z ∈ crossing s u t) : index u z ∈ bins s u t := by
  simp only [index,bins,mem_product,mem_range,Nat.lt_succ_iff]
  exact ⟨Nat.floor_mono (sub_le_sub_left hz.1 u),Nat.floor_mono (sub_le_sub_right hz.2.2.2 u)⟩

lemma bins_iff : k ∈ bins s u t ↔ k.1 ≤ ⌊u-s⌋₊ ∧ k.2 ≤ ⌊t-u⌋₊ := by
  simp only [bins,mem_product,mem_range,Nat.lt_succ_iff]

lemma box_measurable (s u t : ℝ) (k : Index) : MeasurableSet (box s u t k) := by
  have hp : MeasurableSet (crossing s u t) := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)))
  have m : Measurable (index u) := ((measurable_const.sub measurable_fst).nat_floor).prodMk
    (measurable_snd.sub measurable_const).nat_floor
  exact hp.inter (m (measurableSet_singleton k))

lemma box_subset (hs : 0 ≤ s) (ht : t < N) (u : ℝ) (k : Index) :
    box s u t k ⊆ triangle N := by
  rintro z ⟨⟨h₁,h₂,h₃,h₄⟩,_⟩
  exact ⟨hs.trans h₁,h₂.trans h₃,h₄.trans_lt ht⟩

lemma box_area (s u t : ℝ) (k : Index) : volume (box s u t k) ≤ 1 := by
  have h : box s u t k ⊆ Set.Icc (u-k.1-1) (u-k.1) ×ˢ Set.Icc (u+k.2) (u+k.2+1) := by
    rintro z ⟨⟨_,hx,hy,_⟩,rfl⟩
    have a := Nat.floor_le (sub_nonneg.mpr hx.le)
    have b := Nat.floor_le (sub_nonneg.mpr hy.le)
    have c := Nat.lt_floor_add_one (u-z.1)
    have d := Nat.lt_floor_add_one (z.2-u)
    simp only [index,Set.mem_prod,Set.mem_Icc]
    constructor <;> constructor <;> linarith
  refine (measure_mono h).trans_eq ?_
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    show u-(k.1:ℝ)-(u-k.1-1)=1 by ring,show u+(k.2:ℝ)+1-(u+k.2)=1 by ring]
  simp

lemma box_mean (s u t : ℝ) (k : Index) {ρ : Measure Plane} (hr : Intensity ρ) :
    ρ (box s u t k) ≤ 2 := by
  refine (hr.2 (box s u t k)).trans ?_
  rw [two_smul,Measure.add_apply]
  simpa only [one_add_one_eq_two] using add_le_add (box_area s u t k) (box_area s u t k)

lemma Nij_fiber (s u t : ℝ) (C : Cloud) (k : Index) :
    Nij s u t C k = ((crossers s u t C).filter fun z => index u z = k).card := by
  unfold Nij countIn
  congr 1
  ext z
  simp only [box,crossers,mem_filter,Set.mem_setOf_eq,and_assoc]

lemma off_bins (hk : k ∉ bins s u t) (C : Cloud) : term s u t C k = 0 := by
  have he : (crossers s u t C).filter (fun z => index u z = k) = ∅ :=
    filter_eq_empty_iff.mpr fun z hz e => hk (e ▸ index_mem (mem_filter.mp hz).2)
  simp [term,Nij_fiber,he]

theorem eq310 (s u t : ℝ) (C : Cloud) :
    R s u t C ≤ ∑ k ∈ bins s u t, term s u t C k := by
  have m : ∀ z ∈ crossers s u t C, index u z ∈ bins s u t :=
    fun _ hz => index_mem (mem_filter.mp hz).2
  rw [R,←sum_fiberwise_of_maps_to m]
  refine sum_le_sum fun k _ => ?_
  rw [term,Nij_fiber,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨h,rfl⟩ := mem_filter.mp hz
  exact ratio_discount (mem_filter.mp h).2 C

lemma defect_le_sum {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω}
    (h : coherent A ω) (hs : s ≤ u) (ht : u ≤ t) (hn : t < N) :
    defect A ω s u t ≤ ∑ k ∈ bins s u t, term s u t (A N ω) k := by
  rw [defect,logZ_window h hn,logZ_window h (ht.trans_lt hn),logZ_window h hn]
  exact (D_le_R hs ht _).trans (eq310 ..)

end
end FirstBatch.IV.Poisson.Cut
