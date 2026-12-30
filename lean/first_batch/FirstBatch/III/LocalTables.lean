import FirstBatch.III.Kimura

/-! # Binary disagreement intervals and a single adjacent pair -/

noncomputable section
open Finset
namespace FirstBatch.III

/-- The full Fréchet interval of possible disagreement probabilities. -/
def interval (s t : ℝ) := Set.Icc |s-t| (min (s+t) (2-s-t))

theorem interval_iff (s t u : ℝ) :
    u ∈ interval s t ↔ s-t ≤ u ∧ t-s ≤ u ∧ u ≤ s+t ∧ u ≤ 2-s-t := by
  simp only [interval, Set.mem_Icc, abs_le, le_min_iff]
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩
    exact ⟨h₁,by linarith,h₂,h₃⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    exact ⟨⟨by linarith,h₀⟩,h₂,h₃⟩

theorem interval_bounds {s t u : ℝ} (h : u ∈ interval s t) :
    0 ≤ u ∧ u ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (interval_iff ..).mp h
  exact ⟨by linarith, by linarith⟩

namespace Local

def three (s t u : ℝ) (i : Axis) : ℝ := if i = 0 then s else if i = 1 then t else u

@[simp] theorem three_zero (s t u) : three s t u 0 = s := rfl
@[simp] theorem three_one (s t u) : three s t u 1 = t := rfl
@[simp] theorem three_two (s t u) : three s t u 2 = u := rfl

theorem axis_cases : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem read_zero (x : Pair) : read 0 x = x.1 := rfl
theorem read_one (x : Pair) : read 1 x = x.2 := rfl
theorem read_two (x : Pair) : read 2 x = x.1 + x.2 := rfl

def valid (f : Axis → ℝ) : Prop := f 2 ∈ interval (f 0) (f 1)

def cells (f : Axis → ℝ) (x : Pair) : ℝ :=
  if x.1 = 0 then
    if x.2 = 0 then (2 - f 0 - f 1 - f 2)/2 else (f 1 - f 0 + f 2)/2
  else
    if x.2 = 0 then (f 0 - f 1 + f 2)/2 else (f 0 + f 1 - f 2)/2

theorem cells_total (f : Axis → ℝ) : ∑ v, cells f v = 1 := by
  rw [Fintype.sum_prod_type,bit_sum,bit_sum,bit_sum]
  simp [cells]
  ring

theorem valid_iff (f : Axis → ℝ) : valid f ↔ ∀ x, 0 ≤ cells f x := by
  rw [valid,interval_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩ x
    unfold cells
    split_ifs <;> linarith
  · intro h
    have h₀ := h (0,0)
    have h₁ := h (0,1)
    have h₂ := h (1,0)
    have h₃ := h (1,1)
    simp [cells] at h₀ h₁ h₂ h₃
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem alt0 (u v : Bit) : alt 0 (u,v) = (u,v+1) := by
  change (u+0,v+1) = _
  rw [add_zero]
private theorem alt1 (u v : Bit) : alt 1 (u,v) = (u+1,v) := by
  change (u+1,v+0) = _
  rw [add_zero]
private theorem alt2 (u v : Bit) : alt 2 (u,v) = (u+1,v+1) := rfl

theorem cells_pair (f : Axis → ℝ) (x : Pair) (i : Axis) :
    cells f x + cells f (alt i x) = if read i x = 1 then f i else 1-f i := by
  obtain ⟨u,v⟩ := x
  rcases axis_cases i with rfl | rfl | rfl <;>
    rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
    simp only [alt0,alt1,alt2,cells,read_zero,read_one,read_two,bit_double,zero_add,add_zero,
      zero_ne_one,one_ne_zero,↓reduceIte] <;> ring

def bitMass (b : Bit) : ℝ := if b = 1 then 1 else 0

def means (p : Law Pair) (i : Axis) := p.mean fun x => bitMass (read i x)

private theorem means_explicit (p : Law Pair) :
    means p 0 = p (1,0)+p (1,1) ∧ means p 1 = p (0,1)+p (1,1) ∧
    means p 2 = p (0,1)+p (1,0) := by
  simp only [means,Law.mean,Fintype.sum_prod_type,bit_sum,read_zero,read_one,read_two,
    bitMass,bit_double,add_zero,zero_add,zero_ne_one,↓reduceIte,mul_one,mul_zero,and_self]

/-- Three means determine all four cell masses. -/
theorem cells_means (p : Law Pair) (x : Pair) : cells (means p) x = p x := by
  obtain ⟨h₀,h₁,h₂⟩ := means_explicit p
  have ht := p.total
  rw [Fintype.sum_prod_type,bit_sum,bit_sum,bit_sum] at ht
  obtain ⟨u,v⟩ := x
  rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
    simp only [cells,one_ne_zero,↓reduceIte] <;> linarith

theorem means_injective : Function.Injective means := by
  intro p q h
  ext x
  rw [← cells_means p, h, cells_means]

theorem valid_means (p : Law Pair) : valid (means p) := by
  rw [valid_iff]
  intro x
  rw [cells_means]
  exact p.nonneg _

theorem means_of_cells {p : Law Pair} {f : Axis → ℝ} (hp : ∀ x, p x = cells f x) :
    means p = f := by
  obtain ⟨h₀,h₁,h₂⟩ := means_explicit p
  simp only [hp,cells,one_ne_zero,↓reduceIte] at h₀ h₁ h₂
  funext i
  rcases axis_cases i with rfl | rfl | rfl <;> linarith

def pairLaw (f : Axis → ℝ) (hf : valid f) : Law Pair :=
  Law.ofFun (cells f) ((valid_iff _).mp hf) (cells_total f)

@[simp] theorem means_pairLaw (f : Axis → ℝ) (hf : valid f) :
    means (pairLaw f hf) = f := means_of_cells (fun _ => rfl)

theorem disagreement (s t u : ℝ) :
    (∃ p : Law Pair, means p = three s t u) ↔ u ∈ interval s t := by
  constructor
  · rintro ⟨p,h⟩
    have hh := valid_means p
    rw [h] at hh
    exact hh
  · intro h
    exact ⟨pairLaw (three s t u) h, means_pairLaw _ _⟩

def margins (A : Axis → Axis → ℝ) : Margins :=
  Sum.elim (fun i => cells (A i)) (fun j => cells (fun i => A i j))

theorem margins_coherent (A : Axis → Axis → ℝ) : coherent (margins A) := by
  constructor
  · rintro (i|j) <;> simp only [margins, Sum.elim_inl, Sum.elim_inr, cells_total]
  · intro i j u v h
    simp only [margins, Sum.elim_inl, Sum.elim_inr, cells_pair,h]

/-- The 3-column even-parity mixture lemma in mean coordinates. -/
theorem kimura (A : Axis → Axis → ℝ) (hr : ∀ i, valid (A i))
    (hc : ∀ j, valid (fun i => A i j)) :
    ∃ w : Law Pattern,
      (∀ i, means (w.map (fun z => row z i)) = A i) ∧
      (∀ j, means (w.map (fun z => col z j)) = fun i => A i j) := by
  have hn : nonneg (margins A) := by
    rintro (i|j)
    · exact (valid_iff _).mp (hr i)
    · exact (valid_iff _).mp (hc j)
  obtain ⟨w,hw⟩ := mixture (margins A) (margins_coherent A) hn (cells_total _)
  exact ⟨w, fun i => means_of_cells (hw (.inl i)), fun j => means_of_cells (hw (.inr j))⟩

def change (z : Pattern) := z.1 + z.2

def edgeFeasible (f g a : Axis → ℝ) := valid f ∧ valid g ∧ valid a ∧
  ∀ i, a i ∈ interval (f i) (g i)

theorem local_edge (f g a : Axis → ℝ) :
    (∃ w : Law Pattern, means (w.map Prod.fst) = f ∧ means (w.map Prod.snd) = g ∧
      means (w.map change) = a) ↔ edgeFeasible f g a := by
  constructor
  · rintro ⟨w,rfl,rfl,rfl⟩
    refine ⟨valid_means _, valid_means _, valid_means _, ?_⟩
    intro i
    apply (disagreement ..).mp
    refine ⟨w.map (fun z => (read i z.1, read i z.2)), ?_⟩
    funext j
    rcases axis_cases j with rfl | rfl | rfl <;>
      simp only [three_zero,three_one,three_two,means,Law.mean_map,read_zero,read_one,
        read_two,change,read_add]
  · rintro ⟨hf,hg,ha,he⟩
    let A := fun i => three (f i) (g i) (a i)
    have hc (j) : valid (fun i => A i j) := by
      rcases axis_cases j with rfl | rfl | rfl
      · exact hf
      · exact hg
      · exact ha
    obtain ⟨w,_,hw⟩ := kimura A (fun i => he i) hc
    let v := w.map (fun z => (col z 0, col z 1))
    have hc₂ (z : Pattern) : change (col z 0, col z 1) = col z 2 := by
      rfl
    refine ⟨v,?_,?_,?_⟩
    · unfold v
      rw [Law.map_map]
      exact hw 0
    · unfold v
      rw [Law.map_map]
      exact hw 1
    · unfold v
      simp only [Law.map_map,hc₂]
      exact hw 2

end Local
end FirstBatch.III
