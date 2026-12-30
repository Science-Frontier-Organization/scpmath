import FirstBatch.IV.Pixel

/-! # The logarithmic functional on a locally finite planar point configuration -/

open MeasureTheory Finset
open scoped Classical

namespace FirstBatch.IV.Poisson
noncomputable section

variable {Ω : Type*}

def pairwiseFit (p q : Plane) : Prop := p.2 ≤ q.1 ∨ q.2 ≤ p.1

def windowPoints (s t : ℝ) (S : Cloud) :=
  S.filter (fun p => s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t)

def Z (A : ℕ → Ω → Cloud) (ω : Ω) (s t : ℝ) : ℕ :=
  countPacks pairwiseFit (windowPoints s t (A (⌈t⌉₊ + 1) ω))

def logZ (A : ℕ → Ω → Cloud) (ω : Ω) (s t : ℝ) :=
  Real.log (Z A ω s t)

def F (A : ℕ → Ω → Cloud) (ω : Ω) (t : ℝ) := logZ A ω 0 t

def coherent (A : ℕ → Ω → Cloud) (ω : Ω) :=
  ∀ n N : ℕ, n ≤ N → A n ω = (A N ω).filter (fun p => p.2 < (n:ℝ))

variable {A : ℕ → Ω → Cloud} {ω : Ω} {s t u : ℝ} {N : ℕ}

lemma window_consistent (h : coherent A ω) (ht : t < N) (s : ℝ) :
    windowPoints s t (A (⌈t⌉₊ + 1) ω) = windowPoints s t (A N ω) := by
  have hu : t < ((⌈t⌉₊ + 1 : ℕ):ℝ) := by
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil t]
  have hi (n m : ℕ) (hn : t < n) (hnm : n ≤ m) :
      windowPoints s t (A n ω) = windowPoints s t (A m ω) := by
    rw [h n m hnm]
    ext p
    simp only [windowPoints,mem_filter]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.2.2.trans_lt hn⟩,a.2⟩⟩
  exact (hi _ _ hu (le_max_left _ N)).trans (hi _ _ ht (le_max_right _ _)).symm

lemma logZ_window (h : coherent A ω) (ht : t < N) (s : ℝ) :
    logZ A ω s t = logPacks pairwiseFit (windowPoints s t (A N ω)) := by
  unfold logZ Z logPacks
  rw [window_consistent h ht]

lemma logZ_mono (h : coherent A ω) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) :
    logZ A ω s' t' ≤ logZ A ω s t := by
  have hu : t < ((⌈t⌉₊ + 1 : ℕ):ℝ) := by
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil t]
  rw [logZ_window h hu,logZ_window h (ht.trans_lt hu)]
  apply logPacks_mono
  intro p hp
  simp only [windowPoints,mem_filter] at hp ⊢
  exact ⟨hp.1,hs.trans hp.2.1,hp.2.2.1,hp.2.2.2.trans ht⟩

lemma F_mono (h : coherent A ω) : Monotone (F A ω) :=
  fun _ _ ht => logZ_mono h le_rfl ht

lemma logZ_nonneg (A : ℕ → Ω → Cloud) (ω : Ω) (s t : ℝ) : 0 ≤ logZ A ω s t :=
  logPacks_nonneg _ _

lemma F_nonneg (A : ℕ → Ω → Cloud) (ω : Ω) (t : ℝ) : 0 ≤ F A ω t :=
  logZ_nonneg _ _ _ _

end
end FirstBatch.IV.Poisson
