import FirstBatch.IV.Raw

/-! # Merging the labelled copies and correcting the intensities -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Slot
noncomputable section

variable {b n : ℕ} {R : ℝ} {P : FiniteLaw (State b)} {e : Grid.Edge}

def key (a : Label b) : Grid.Edge := (a.2,a.1.1+1)
def short (b n : ℕ) (R : ℝ) :=
  (range n ×ˢ Icc 1 n).filter (fun e => e.1 ∈ admissible b e.2 R)
def fromSlots (n : ℕ) (R : ℝ) (x : State b) := (raw n R x).image key

@[simp] lemma mem_short : e ∈ short b n R ↔
    e.1 < e.2 ∧ e.2 ≤ n ∧ clock b e.2 - clock b e.1 ≤ R := by
  simp only [short,mem_filter,mem_product,mem_range,mem_Icc,admissible]
  exact ⟨fun h => ⟨h.2.1,h.1.2.2,h.2.2⟩,
    fun h => ⟨⟨h.1.trans_le h.2.1,Nat.zero_lt_of_lt h.1,h.2.1⟩,h.1,h.2.2⟩⟩

lemma short_subset (b n : ℕ) (R : ℝ) : short b n R ⊆ Grid.window 0 (n+1) := by
  intro e he
  rw [mem_short] at he
  rw [Grid.mem_window]
  omega

lemma key_mem {a : Label b} (ha : a ∈ bank b n R) : key a ∈ short b n R := by
  rcases a with ⟨⟨i,l⟩,j⟩
  simp only [mem_bank,mem_slots,targets,admissible,mem_filter,mem_range] at ha
  exact mem_short.mpr ⟨ha.2.1,ha.1,ha.2.2⟩

lemma fromSlots_subset (n : ℕ) (R : ℝ) (x : State b) :
    fromSlots n R x ⊆ short b n R :=
  image_subset_iff.mpr fun _ he => key_mem (raw_subset _ _ _ he)

lemma short_sum (b n : ℕ) (R : ℝ) (f : Grid.Edge → ℝ) :
    ∑ e ∈ short b n R, f e = ∑ i ∈ Icc 1 n, ∑ j ∈ admissible b i R, f (j,i) := by
  rw [short,sum_filter,sum_product,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have he : (range n).filter (· ∈ admissible b i R) = admissible b i R := by
    ext j
    rw [mem_filter]
    exact and_iff_right_of_imp fun hj => mem_range.mpr
      ((mem_range.mp (mem_filter.mp hj).1).trans_le (mem_Icc.mp hi).2)
  rw [← sum_filter,he]

lemma bank_fiber (he : e ∈ short b n R) :
    (bank b n R).filter (fun a => key a = e) =
      (univ : Finset (Fin b)).image (fun l => ((e.2-1,l),e.1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_short.mp he
  ext ⟨⟨i,l⟩,j⟩
  simp only [mem_filter,mem_bank,mem_slots,targets,admissible,mem_range,mem_image,
    mem_univ,true_and,key,Prod.mk.injEq,Prod.ext_iff]
  constructor
  · rintro ⟨_,he,hj⟩
    exact ⟨l,⟨by omega,rfl⟩,by omega⟩
  · rintro ⟨l',⟨hi,_⟩,hj⟩
    have hi' : i+1 = e.2 := by omega
    rw [hi',← hj]
    exact ⟨⟨by omega,h₁,h₃⟩,rfl,rfl⟩

def slotMass (b : ℕ) (e : Grid.Edge) := (b:ℝ)/e.2

lemma slotMass_sum (he : e ∈ short b n R) :
    slotMass b e = ∑ a ∈ (bank b n R).filter (fun a => key a = e), rawRate a := by
  rw [bank_fiber he,sum_image (by
    intro i _ j _ h
    exact congrArg (fun a : Label b => a.1.2) h)]
  have he' := mem_short.mp he
  have h : e.2-1+1 = e.2 := by omega
  simp [rawRate,slotMass,← Nat.cast_add_one,h,div_eq_mul_inv]

/-- All short coarse boxes jointly, with rate `b/i` in row `i`. -/
theorem merged_law (h : Coupled b n R P) (f : Grid.Config → ℝ) :
    P.avg (fun x => f (fromSlots n R x)) =
      (bits (occupiedProb ∘ slotMass b) (short b n R)).avg f := by
  unfold fromSlots
  rw [raw_law h (fun S => f (S.image key))]
  refine Eq.trans ?_ (merge_occupied (A := bank b n R) (e := key) (w := rawRate)
    (v := slotMass b) (fun a _ => by unfold rawRate; positivity)
    (fun _ he => slotMass_sum he) f)
  apply FiniteLaw.avg_congr
  intro S hs
  have hS : S.image key ⊆ short b n R :=
    image_subset_iff.mpr fun _ he => key_mem ((bits_atoms _).mp hs he)
  rw [inter_eq_left.mpr hS]

def area (w : ℕ → ℝ) (e : Grid.Edge) := w e.1 * w e.2
def supplement (b : ℕ) (w : ℕ → ℝ) (e : Grid.Edge) := area w e - slotMass b e

lemma slotMass_le (hb : 0 < b) {w : ℕ → ℝ} (hw : ∀ i, width b i ≤ w i)
    (he : e ∈ short b n R) : slotMass b e ≤ area w e :=
  (match_direction hb (mem_short.mp he).1).le.trans (mul_le_mul
    (hw _) (hw _) (width_nonneg _ _) ((width_nonneg _ _).trans (hw _)))

lemma supplement_nonneg (hb : 0 < b) {w : ℕ → ℝ} (hw : ∀ i, width b i ≤ w i)
    (he : e ∈ short b n R) : 0 ≤ supplement b w e :=
  sub_nonneg.mpr (slotMass_le hb hw he)

lemma exact_supplement (b n : ℕ) (hR : 0 ≤ R) :
    ∑ e ∈ short b n R, supplement b (width b) e ≤ R^2 / 4 * (1+Real.log (n+1)) := by
  rw [short_sum]
  exact match_total_le b n hR

def extra (b n : ℕ) (R : ℝ) (w : ℕ → ℝ) :=
  bits (occupiedProb ∘ supplement b w) (short b n R)

/-- Independent supplementation of the missing area, with all duplicates
collapsed by a union. -/
theorem supplemented_law (h : Coupled b n R P) (hb : 0 < b)
    {w : ℕ → ℝ} (hw : ∀ i, width b i ≤ w i) (f : Grid.Config → ℝ) :
    (P.pair (extra b n R w)).avg (fun z => f (fromSlots n R z.1 ∪ z.2)) =
      (bits (occupiedProb ∘ area w) (short b n R)).avg f := by
  apply law_of_avoidance (X := fun z => fromSlots n R z.1 ∪ z.2) (Y := id)
    (A := short b n R) (fun z hz => union_subset (fromSlots_subset _ _ _)
      ((bits_atoms _).mp ((FiniteLaw.mem_pair _ _).mp hz).2))
    (fun _ hs => (bits_atoms _).mp hs)
  intro T ht
  have he (S B : Grid.Config) :
      emptyBox T (S ∪ B) = emptyBox T S * emptyBox T B := by
    simp only [emptyBox,union_inter_distrib_right,union_eq_empty]
    split_ifs <;> simp_all
  simp_rw [he]
  rw [FiniteLaw.avg_pair_mul _ _ (fun x => emptyBox T (fromSlots n R x)) (emptyBox T),
    merged_law h (emptyBox T)]
  have hp (i) (_ : i ∈ T) : 0 ≤ slotMass b i := by unfold slotMass; positivity
  have hq (i) (hi : i ∈ T) := supplement_nonneg hb hw (ht hi)
  have hu (i) (hi : i ∈ T) := (hp i hi).trans (slotMass_le hb hw (ht hi))
  change _ = (bits _ _).avg (fun S => emptyBox T S)
  rw [avg_emptyBox_exp ht hp,avg_emptyBox_exp ht hq,avg_emptyBox_exp ht hu,
    ← Real.exp_add]
  simp only [supplement,sum_sub_distrib]
  congr 1
  ring

end
end FirstBatch.IV.Slot
