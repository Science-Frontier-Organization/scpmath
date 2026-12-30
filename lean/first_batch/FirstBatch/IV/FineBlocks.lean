import FirstBatch.IV.FineMoments
import FirstBatch.IV.LongClock
import FirstBatch.IV.LongCost

/-! # Exponential suppression inside a long fine interval -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid

variable {b n a u r p i j : ℕ} {R : ℝ} {e : Edge}

def kept (b n : ℕ) (R : ℝ) :=
  (active b n).filter fun e => clock b (index b n e.2) - clock b (index b n e.1) ≤ R

def fineWindow (b n a r : ℕ) :=
  window (mark b (mesh b n) a) (mark b (mesh b n) r)

def fineBlock (b n : ℕ) (R : ℝ) (a r : ℕ) := kept b n R ∩ fineWindow b n a r

def fineG (b n : ℕ) (R : ℝ) (a r : ℕ) (S : Config) :=
  G (S ∩ fineBlock b n R a r)

lemma fineBlock_subset (b n a r : ℕ) (R : ℝ) : fineBlock b n R a r ⊆ fineSet b n :=
  inter_subset_left.trans ((filter_subset _ _).trans (active_subset b n))

lemma fineWindow_eq (hb : 0 < b) :
    e ∈ fineWindow b n a r ↔
      a ≤ index b n e.1 ∧ e.1 < e.2 ∧ index b n e.2 < r := by
  rw [fineWindow,mem_window,← code_ge hb (mesh_pos b n),← code_lt hb (mesh_pos b n)]

lemma active_iff (hb : 0 < b) :
    e ∈ active b n ↔ e.1 < e.2 ∧ index b n e.2 ≤ n := by
  rw [active,mem_window,← code_lt hb (mesh_pos b n)]
  exact ⟨fun h => ⟨h.2.1,Nat.le_of_lt_succ h.2.2⟩,
    fun h => ⟨Nat.zero_le _,h.1,Nat.lt_succ_of_le h.2⟩⟩

lemma fineBlock_full (hb : 0 < b) (hR : stepSize b ≤ R) (hu : u ≤ n) (h : Block b a u) :
    fineBlock b n R a u = fineWindow b n a u := by
  apply inter_eq_right.mpr
  intro e he
  obtain ⟨h₁,h₂,h₃⟩ := (fineWindow_eq hb).mp he
  refine mem_filter.mpr ⟨(active_iff hb).mpr ⟨h₂,h₃.le.trans hu⟩,?_⟩
  exact (sub_le_sub (clock_mono b h₃.le) (clock_mono b h₁)).trans (h.upper.trans hR)

lemma fineG_split (hb : 0 < b) (ha : a ≤ u) (hr : u ≤ r)
    (n : ℕ) (R : ℝ) (S : Config) :
    fineG b n R a r S ≤ fineG b n R a u S * fineG b n R u r S := by
  have h₁ : fineWindow b n a u ⊆ fineWindow b n a r :=
    window_mono le_rfl ((mark_strict hb (mesh_pos b n)).monotone hr)
  have h₂ : fineWindow b n u r ⊆ fineWindow b n a r :=
    window_mono ((mark_strict hb (mesh_pos b n)).monotone ha) le_rfl
  have h₃ : S ∩ fineBlock b n R a r ⊆ fineWindow b n a r :=
    inter_subset_right.trans inter_subset_right
  have h₄ := G_submul h₃ (mark b (mesh b n) u)
  change _ ≤ G (S ∩ fineBlock b n R a r ∩ fineWindow b n a u) *
    G (S ∩ fineBlock b n R a r ∩ fineWindow b n u r) at h₄
  simp only [fineBlock,inter_assoc,inter_eq_right.mpr h₁,inter_eq_right.mpr h₂] at h₄
  exact h₄

lemma fineG_block (hb : 0 < b) (hR : stepSize b ≤ R) (hu : u ≤ n) (h : Block b a u) :
    (bits (base (mesh b n)) (fineBlock b n R a u)).avg G ≤ 3/4 := by
  let M := mesh b n
  let p := base M
  have he : mark b M a + 2*M ≤ mark b M u := h.fine hb (Nat.le_succ_of_le hu)
  rw [fineBlock_full hb hR hu h]
  refine (discount_submul p (Nat.le_add_right _ _) he).trans ?_
  exact (mul_le_of_le_one_right (discount_nonneg _ _ _) (discount_le_one _ _ _)).trans
    (discount_block (base_regular (mesh_pos b n)) _)

lemma fineG_step (hb : 0 < b) (hR : stepSize b ≤ R) (hu : u ≤ r) (hr : r ≤ n)
    (h : Block b a u) :
    (fineLaw b n).avg (fineG b n R a r) ≤ (3/4) * (fineLaw b n).avg (fineG b n R u r) := by
  have h₁ := (fineLaw b n).avg_mono
    (fun S _ => fineG_split hb h.order.le hu n R S)
  have h₂ : Disjoint (fineBlock b n R a u) (fineBlock b n R u r) :=
    (window_disjoint le_rfl).mono inter_subset_right inter_subset_right
  have hs := union_subset (fineBlock_subset b n a u R) (fineBlock_subset b n u r R)
  have hp := avg_bits_independent_of_subset (base (mesh b n)) h₂ hs G G
  have he : (fineLaw b n).avg (fineG b n R u r) =
      (bits (base (mesh b n)) (fineBlock b n R u r)).avg G :=
    avg_bits_restrict _ (fineBlock_subset _ _ _ _ _) G
  rw [he]
  exact (h₁.trans_eq hp).trans (mul_le_mul_of_nonneg_right
    (fineG_block hb hR (hu.trans hr) h) (FiniteLaw.avg_nonneg _ fun _ _ => (G_pos _).le))

theorem fineG_long (hb : 0 < b) (hr : r ≤ n) (hl : Long b (cutoff b p) a r) :
    (fineLaw b n).avg (fineG b n (cutoff b p) (a+1) r) ≤ (3/4)^p :=
  iterate_blocks (G := fun a r => (fineLaw b n).avg (fineG b n (cutoff b p) a r)) hb
    (fun _ _ => FiniteLaw.avg_le _ fun _ _ => G_le_one _)
    (fun _ _ _ _ => fineG_step hb (cutoff_ge _ _)) (Nat.succ_pos _) hr (hl.gap hb)

end
end FirstBatch.IV.ClockGrid
