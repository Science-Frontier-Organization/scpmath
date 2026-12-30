import FirstBatch.IV.PPPMatchCounts

/-! # Which pointers and positions are shared in the slot construction -/

namespace FirstBatch.IV.Poisson.Marked
open MeasureTheory ProbabilityTheory Finset Discrepancy
open scoped Classical
noncomputable section

variable {b i : ℕ} {R : ℝ}

lemma spread_support (hb : 0 < b) (i : ℕ) {s : Finset ℕ} (hs : s.Nonempty) :
    ∀ᵐ p ∂spread b i s, label b p ∈ s ∧ p ∈ box b i (label b p) := by
  rw [ae_iff]
  refine mixture_null _ hs fun j hj => ?_
  apply ae_iff.mp
  filter_upwards [uniform_box hb i j] with p hp
  rw [label_box hb hp]
  exact ⟨hj,hp⟩

lemma slot_false_ae (b : ℕ) (hi : 0 < i) (R : ℝ) :
    ∀ᵐ x ∂(slot b i R).law, bit x.1 = false → pointer b x ∉ admissible b i R := by
  have h : ∀ᵐ x ∂(slot b i R).law, ∀ k, k ∈ admissible b i R →
      ¬(bit x.1 = false ∧ pointer b x = k) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k ∈ admissible b i R
    · simp only [hk,true_implies]
      rw [ae_iff,← measureReal_eq_zero_iff]
      simpa [long,hk] using slot_long b hi R k
    · simp [hk]
  filter_upwards [h] with x hx
  exact fun hbit hmem => hx _ hmem ⟨hbit,rfl⟩

lemma slot_true_ae (hb : 0 < b) (i : ℕ) (R : ℝ) :
    ∀ᵐ x ∂(slot b i R).law, bit x.1 = true →
      pointer b x ∈ admissible b i R ∧ x.2.1 0 ∈ box b i (pointer b x) := by
  rcases (admissible b i R).eq_empty_or_nonempty with h | h
  · filter_upwards [no_admissible h] with x hx
    simp [hx.2]
  · have hm := position_law (slot b i R) 0
    filter_upwards [hm.quasiMeasurePreserving.ae (spread_support hb i h)] with x hx
    intro h'
    rw [pointer_of_free b h']
    exact hx

def good (b i : ℕ) (R : ℝ) (x : Draw) :=
  pointer b x < i ∧
  (bit x.1 = false → pointer b x ∉ admissible b i R) ∧
  (bit x.1 = true → pointer b x ∈ admissible b i R ∧ x.2.1 0 ∈ box b i (pointer b x))

lemma good_ae (hb : 0 < b) (hi : 0 < i) (R : ℝ) :
    ∀ᵐ x ∂(slot b i R).law, good b i R x :=
  (pointer_valid hb hi R).and ((slot_false_ae b hi R).and (slot_true_ae hb i R))

lemma pointer_draw (b n : ℕ) (s : ℕ × Fin b) :
    MeasurePreserving (fun ω : Joint => ω.1 (index s)) (joint b n)
      (slot b (s.1+1) (Discrepancy.cutoff n)).law := by
  let f := fun i => (data b (Discrepancy.cutoff n) i).law
  exact (PPP.projection f (index s)).comp (first_law b n)

lemma all_good (hb : 0 < b) (n : ℕ) :
    ∀ᵐ ω ∂joint b n, ∀ s : ℕ × Fin b,
      good b (s.1+1) (Discrepancy.cutoff n) (ω.1 (index s)) :=
  ae_all_iff.mpr fun s => (pointer_draw b n s).quasiMeasurePreserving.ae
    (good_ae hb (Nat.succ_pos _) _)

lemma ptr_eq {n : ℕ} {ω : Joint} {s : ℕ × Fin b}
    (hg : good b (s.1+1) (Discrepancy.cutoff n) (ω.1 (index s))) :
    (ptr b ω s).val = pointer b (ω.1 (index s)) := by
  simp [ptr,pointers,select,hg.1]

end
end FirstBatch.IV.Poisson.Marked
