import FirstBatch.IV.Deletion

/-! # Selecting one disjoint witness per occupied window

This formulation allows an arbitrary subfamily of long intervals to be
removed, including a different choice at each prefix.
-/

open Finset
open scoped Classical

namespace FirstBatch.IV.Windows
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A D : Finset ι} {Q : ι → ι → Prop}
    {d : ℕ} {H : Finset ℕ}

def Witnesses (Q : ι → ι → Prop) (d : ℕ) (A : Finset ι) (a : ι) :=
  ∃ W ⊆ A, d ≤ W.card ∧ (W : Set ι).Pairwise Q ∧
    ∀ i ∈ W, ∀ j, Q a j → Q i j

lemma select [Nonempty ι] {a : ι} {Fits : ℕ → ι → Prop}
    (hs : Symmetric Q) (hi : ∀ x ∈ A, ¬ Q x x) (hc : d ≤ H.card)
    (he : ∀ r ∈ H, ∃ w, Fits r w)
    (ha : ∀ r ∈ H, ∀ w, Fits r w → w ∈ A)
    (hf : ∀ r ∈ H, ∀ w, Fits r w → ∀ j, Q a j → Q w j)
    (hp : ∀ r ∈ H, ∀ s ∈ H, r < s → ∀ x y, Fits r x → Fits s y → Q x y) :
    Witnesses Q d A a := by
  choose! f h using he
  have hq (r) (hr : r ∈ H) (s) (ht : s ∈ H) (hne : r ≠ s) : Q (f r) (f s) := by
    rcases lt_or_gt_of_ne hne with h'|h'
    · exact hp r hr s ht h' _ _ (h r hr) (h s ht)
    · exact hs (hp s ht r hr h' _ _ (h s ht) (h r hr))
  have hinj : Set.InjOn f H := by
    intro r hr s ht heq
    by_contra hne
    exact hi _ (ha r hr _ (h r hr)) (heq.symm ▸ hq r hr s ht hne)
  refine ⟨H.image f,?_,by rwa [card_image_of_injOn hinj],?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact ha r hr _ (h r hr)
  · intro x hx y hy hne
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨s,ht,rfl⟩ := mem_image.mp hy
    exact hq r hr s ht (fun heq => hne (congrArg _ heq))
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact hf r hr _ (h r hr)

def loss (Q : ι → ι → Prop) (A D : Finset ι) :=
  logPacks Q A - logPacks Q (A \ D)

lemma loss_nonneg (Q : ι → ι → Prop) (A D : Finset ι) : 0 ≤ loss Q A D :=
  sub_nonneg.mpr (logPacks_mono Q sdiff_subset)

lemma loss_le (hs : Symmetric Q) (hd : D ⊆ A) : loss Q A D ≤ D.card := by
  have h := delete_cost hs (A \ D) D
  rw [sdiff_union_of_subset hd] at h
  exact h.trans (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

theorem witnessed_loss (hs : Symmetric Q) (hi : ∀ x ∈ A, ¬ Q x x)
    (hd : D ⊆ A) (h : ∀ a ∈ D, Witnesses Q d (A \ D) a) :
    loss Q A D ≤ D.card * (1/2:ℝ)^d := by
  let R (i j : ι) := i ≠ j ∧ Q i j
  have hs' : Symmetric R := fun _ _ he => ⟨he.1.symm,hs he.2⟩
  have hi' : Irreflexive R := fun _ he => he.1 rfl
  have he (S : Finset ι) : logPacks R S = logPacks Q S := by
    unfold logPacks
    rw [countPacks_congr (Q := Q) (R := R)
      (fun _ _ _ _ hn => and_iff_right hn)]
  have hw : Certified R (fun _ => 0) (A \ D) D d := by
    intro a ha
    obtain ⟨W,hW,hc,hp,hf⟩ := h a ha
    refine ⟨W,fun _ hx => mem_filter.mpr ⟨hW hx,le_rfl⟩,hc,
      fun _ hx _ hy hn => ⟨hn,hp hx hy hn⟩,?_⟩
    intro x hx y hy
    have hxy := hf x hx y hy.2
    exact ⟨fun h' => hi x (mem_sdiff.mp (hW hx)).1 (h'.symm ▸ hxy),hxy⟩
  have hx := certified_delete hs' hi' hw
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 hy) 0
  rw [sdiff_union_of_subset hd,he,he] at hx
  simpa [past,loss,div_pow] using hx

end
end FirstBatch.IV.Windows
