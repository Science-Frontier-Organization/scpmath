import FirstBatch.V.IID

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

/-- For 2k+1 samples in [0,1], the middle order statistic is the
minimum over strict majorities of their maximum. This formula is
measurable, permits ties, and only uses the advertised finite prefix. -/
def block (k : ℕ) (f : ℕ → ℝ) (s : Finset ℕ) :=
  if h : k < s.card then s.sup' (card_pos.mp ((Nat.zero_le _).trans_lt h)) f else 1

def median (k : ℕ) (f : ℕ → ℝ) :=
  (range (2*k+1)).powerset.inf' ⟨∅,mem_powerset.mpr (empty_subset _)⟩ (block k f)

theorem middle {k : ℕ} {G : Finset ℕ} {L U : ℝ} {f : ℕ → ℝ}
    (sub : G ⊆ range (2*k+1)) (big : k < G.card)
    (hL : L ≤ 1) (h : ∀ i ∈ G, L ≤ f i ∧ f i ≤ U) :
    L ≤ median k f ∧ median k f ≤ U := by
  unfold median
  constructor
  · apply (Finset.le_inf'_iff _ _).mpr
    intro s hs
    unfold block
    split_ifs with g
    · obtain ⟨i,hi⟩ := inter_nonempty_of_card_lt_card_add_card (mem_powerset.mp hs) sub
        (by rw [card_range]; omega)
      obtain ⟨u,v⟩ := mem_inter.mp hi
      exact le_sup'_of_le _ u (h i v).1
    · exact hL
  · exact inf'_le_of_le _ (mem_powerset.mpr sub) (by
      rw [block,dif_pos big]
      exact (Finset.sup'_le_iff _ _).mpr (fun i hi => (h i hi).2))

theorem median_range (k : ℕ) (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ median k f ∧ median k f ≤ 1 :=
  middle (G:=range (2*k+1)) (by exact Subset.rfl) (by rw [card_range]; omega) zero_le_one
    (fun i _ => h i)

theorem meas_sup {β : Type*} [MeasurableSpace β] [SemilatticeSup β] [MeasurableSup₂ β] {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : α → ι → β)
    (hf : ∀ i, Measurable fun x => f x i) : Measurable (fun x => s.sup' hs (f x)) := by
  have e : (fun x => s.sup' hs (f x)) = s.sup' hs (fun i x => f x i) := by
    funext x
    simp
  rw [e]
  exact Finset.measurable_sup' hs (fun i _ => hf i)

theorem meas_inf {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : α → ι → ℝ)
    (hf : ∀ i, Measurable fun x => f x i) : Measurable (fun x => s.inf' hs (f x)) :=
  meas_sup (β:=ℝᵒᵈ) hs f hf

theorem meas_median (k : ℕ) {f : α → ℕ → ℝ} (hf : ∀ i, Measurable fun x => f x i) :
    Measurable (fun x => median k (f x)) := by
  unfold median
  apply meas_inf _ (fun x => block k (f x))
  intro s
  unfold block
  by_cases big : k < s.card
  · simp only [dif_pos big]
    exact meas_sup _ _ hf
  · simp only [dif_neg big]
    exact measurable_const

end
end FirstBatch.V
