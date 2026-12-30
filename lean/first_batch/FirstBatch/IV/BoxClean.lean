import FirstBatch.IV.BoxRows
import FirstBatch.IV.CLTCollision

/-! # Collision-free endpoint order and all-prefix comparison, §5.5 -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Boxes
noncomputable section
open Poisson Windows ClockGrid

variable {b n : ℕ} {R : ℝ} {r : ℕ × ℕ} {x : Sample b} {S : Cloud} {y z : Plane}

def survivors (S : Cloud) (b n : ℕ) (R : ℝ) :=
  cShort S b n R \ Collision.removed b n R S

lemma incident_at (hb : 0 < b) (hy : y ∈ cShort S b n R)
    {l : Collision.Cell n} (hl : l.val = (cKey b y).1 ∨ l.val = (cKey b y).2) :
    y ∈ Collision.incident b R l := by
  have hr := ckey_mem hb y hy
  have h := Marked.pair_lt hr
  have hk := (mem_Icc.mp (Marked.pair_mem.mp hr).1).2
  have hu := (mem_filter.mp (Marked.pair_mem.mp hr).2).2
  have he : y ∈ Collision.link b R (cKey b y).2 (cKey b y).1 := by
    have ha : |clock b (cKey b y).2 - clock b (cKey b y).1| ≤ R := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (clock_mono b h.le))]
      exact hu
    rw [Collision.link,if_pos ⟨h.ne,ha⟩,min_eq_left h.le,max_eq_right h.le]
    exact ckey_box hb hy
  rcases hl with hl|hl
  · refine Set.mem_iUnion.mpr ⟨⟨_,Nat.lt_succ_of_le (h.le.trans hk)⟩,?_⟩
    rw [hl,Collision.link_symm]
    exact he
  · refine Set.mem_iUnion.mpr ⟨⟨_,Nat.lt_succ_of_le hk⟩,?_⟩
    rw [hl]
    exact he

lemma endpoint_unique (hb : 0 < b) (hy : y ∈ survivors S b n R)
    (hz : z ∈ survivors S b n R)
    (he : (cKey b y).1 = (cKey b z).1 ∨ (cKey b y).1 = (cKey b z).2) :
    y = z := by
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have hz' := (mem_sdiff.mp hz).1
  let l : Collision.Cell n := ⟨(cKey b y).1,Nat.lt_succ_of_le
    (mem_Icc.mp (Marked.pair_mem.mp (ckey_mem hb y hy)).1).2⟩
  exact Collision.survivor_unique (i := l)
    (mem_sdiff.mpr ⟨(mem_filter.mp hy).1,hn⟩) (mem_filter.mp hz').1
    (incident_at hb hy (Or.inl rfl)) (incident_at hb hz' he)

lemma survivors_inj (hb : 0 < b) (S : Cloud) (n : ℕ) (R : ℝ) :
    Set.InjOn (cKey b) ↑(survivors S b n R) :=
  fun _ hy _ hz he => endpoint_unique hb hy hz (Or.inl (congrArg Prod.fst he))

lemma order_matches (hb : 0 < b) (hy : y ∈ survivors S b n R)
    (hz : z ∈ survivors S b n R) (hne : y ≠ z)
    {s t : ℕ × Fin b} (hs : dKey x s = cKey b y) (ht : dKey x t = cKey b z) :
    pairwiseFit y z ↔ sep (pointerArc (history x)) s t := by
  have ay := ckey_box hb (mem_sdiff.mp hy).1
  have az := ckey_box hb (mem_sdiff.mp hz).1
  have h₁ : (cKey b y).1 ≠ (cKey b z).2 :=
    fun he => hne (endpoint_unique hb hy hz (Or.inr he))
  have h₂ : (cKey b z).1 ≠ (cKey b y).2 :=
    fun he => hne.symm (endpoint_unique hb hz hy (Or.inr he))
  change _ ↔ ((dKey x s).1 ≤ (dKey x t).2 ∨ (dKey x t).1 ≤ (dKey x s).2)
  rw [hs,ht]
  exact or_congr (inCell_le_iff ay.2 az.1 h₁).symm (inCell_le_iff az.2 ay.1 h₂).symm

theorem short_compare (hb : 0 < b) (x : Sample b) (S : Cloud) (n : ℕ) (R : ℝ) (m : ℕ) :
    |logPacks (sep (pointerArc (history x))) (past (Prod.fst ∘ dKey x) m (dShort x n R)) -
      logPacks pairwiseFit (past (Prod.fst ∘ cKey b) m (cShort S b n R))| ≤
    Marked.mismatch x S n R + 4*(Collision.J b n R S:ℝ) := by
  letI : Nonempty (ℕ × Fin b) := ⟨(0,⟨0,hb⟩)⟩
  have hu := compare (sep_symm (pointerArc (history x))) fit_symm
    (dkey_mem (x := x) (n := n) (R := R)) (ckey_mem hb (S := S))
    (survivors_inj hb S n R)
    (fun _ hy _ hz hne _ _ hs ht => order_matches hb hy hz hne hs ht) Prod.fst m
  rw [variation_eq hb] at hu
  have hc : ((Collision.removed b n R S).card:ℝ) ≤ 2*Collision.J b n R S := by
    exact_mod_cast Collision.removed_le b n R S
  exact hu.trans (add_le_add le_rfl (by linarith))

end
end FirstBatch.IV.Boxes
