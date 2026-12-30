import FirstBatch.IV.BlockTest
import FirstBatch.IV.LongCost
import FirstBatch.IV.Match

/-! # Exponential suppression inside a long pointer -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot

variable {b n a u r p : ℕ} {R : ℝ} {P : FiniteLaw (State b)} {x y : State b}

def discBlock (n : ℕ) (R : ℝ) (a r : ℕ) (x : State b) :=
  (selected n R x).filter fun s => a ≤ (target x s).val ∧ s.1+1 < r

def discG (n : ℕ) (R : ℝ) (a r : ℕ) (x : State b) :=
  inverseCount (sep (pointerArc (path x))) (discBlock n R a r x)

lemma discG_nonneg (n : ℕ) (R : ℝ) (a r : ℕ) (x : State b) : 0 ≤ discG n R a r x :=
  (inverse_pos _ _).le

lemma discG_dep (n : ℕ) (R : ℝ) (a r : ℕ) (x y : State b)
    (h : ∀ s ∈ slots b n, a ≤ s.1+1 → x s = y s) :
    discG n R a r x = discG n R a r y := by
  have he (s : Index b) (hs : s ∈ slots b n) (ha : a ≤ s.1+1) : target x s = target y s := by
    simp [target,h s hs ha]
  have hm : discBlock n R a r x = discBlock n R a r y := by
    ext s
    simp only [discBlock,selected,mem_filter]
    by_cases hs : s ∈ slots b n
    · by_cases ha : a ≤ s.1+1
      · rw [he s hs ha]
      · have h₁ := (target x s).isLt
        have h₂ := (target y s).isLt
        simp [show ¬a ≤ (target x s).val by omega,show ¬a ≤ (target y s).val by omega]
    · simp [hs]
  rw [discG,discG,← hm]
  have hs (s : Index b) (hs : s ∈ discBlock n R a r x) :
      pointerArc (path x) s = pointerArc (path y) s := by
    obtain ⟨hs,h₁,_⟩ := mem_filter.mp hs
    have h₂ := he s (mem_filter.mp hs).1 (h₁.trans (target x s).isLt.le)
    simp [pointerArc,path,h₂]
  unfold inverseCount
  congr 2
  apply countPacks_congr
  intro i hi j hj _
  rw [sep,sep,hs i hi,hs j hj]

lemma discG_split (n : ℕ) (R : ℝ) (x : State b) (ha : a ≤ u) (hr : u ≤ r) :
    discG n R a r x ≤ discG n R a u x * discG n R u r x := by
  apply inverse_split (sep_symm _)
  · rw [disjoint_left]
    intro s hs hs'
    have h₁ := (mem_filter.mp hs).2.2
    have h₂ := (mem_filter.mp hs').2.1
    have h₃ := (target x s).isLt
    omega
  · intro s hs
    obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs,h₁,h₂.trans_le hr⟩
  · intro s hs
    obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs,ha.trans h₁,h₂⟩
  · intro i hi j hj
    exact Or.inl ((mem_filter.mp hi).2.2.le.trans (mem_filter.mp hj).2.1)

lemma empty_test (hb : 0 < b) (hx : valid n R x) (ha : 0 < a) (hu : u ≤ n)
    (h : Block b a u) (hR : stepSize b ≤ R) (he : discBlock n R a u x = ∅) :
    testBlock hb a u x = 1 := by
  apply prod_eq_one
  intro i hi
  unfold missBlock
  apply if_pos
  rw [mem_range]
  obtain ⟨hai,hiu⟩ := mem_Ico.mp hi
  let s := first hb i
  have hs : s ∈ slots b n := first_valid hb hi hu ha
  have hsi : s.1+1 = i := first_row hb (ha.trans_le hai)
  by_contra! hn
  have h₁ : a ≤ (target x s).val := by rw [hx.target_eq hs]; exact hn
  have h₂ : (target x s).val ∈ targets R s := by
    refine mem_filter.mpr ⟨mem_range.mpr (target x s).isLt,?_⟩
    rw [congrArg (clock b) hsi]
    exact (sub_le_sub (clock_mono b hiu.le) (clock_mono b h₁)).trans (h.upper.trans hR)
  have hs' : s ∈ discBlock n R a u x := mem_filter.mpr
    ⟨mem_filter.mpr ⟨hs,h₂⟩,h₁,by rwa [hsi]⟩
  simp [he] at hs'

lemma discG_step (hp : Coupled b n R P) (hb : 0 < b) (hR : stepSize b ≤ R)
    (ha : 0 < a) (hu : u ≤ r) (hr : r ≤ n) (h : Block b a u) :
    P.avg (discG n R a r) ≤ (3/4) * P.avg (discG n R u r) := by
  let G := discG n R u r (b := b)
  have he (x : State b) (hx : x ∈ P.atoms) :
      discG n R a r x ≤ (G x + testBlock hb a u x * G x) * (1/2:ℝ) := by
    have hv : valid n R x := hp.support x hx
    have h₁ : (if discBlock n R a u x = ∅ then (1:ℝ) else 0) ≤ testBlock hb a u x := by
      split
      · next he => exact (empty_test hb hv ha (hu.trans hr) h hR he).ge
      · exact test_nonneg _ _ _ _
    have h₂ : discG n R a u x ≤ (1 + testBlock hb a u x) * (1/2) :=
      (inverse_half _ _).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₁) (by norm_num))
    refine (discG_split n R x h.order.le hu).trans ?_
    exact (mul_le_mul_of_nonneg_right h₂ (discG_nonneg _ _ _ _ _)).trans_eq
      (by unfold G; ring)
  refine (P.avg_mono he).trans ?_
  rw [FiniteLaw.avg_mul_const,FiniteLaw.avg_add,
    test_factor hp hb ha (hu.trans hr) G (discG_dep n R u r)]
  have h₁ : 0 ≤ P.avg G := P.avg_nonneg fun _ _ => discG_nonneg _ _ _ _ _
  change _ ≤ (3/4)*P.avg G
  linarith [mul_le_mul_of_nonneg_right (h.test_probability hb ha) h₁]

theorem discG_long (hp : Coupled b n (cutoff b p) P) (hb : 0 < b)
    (hr : r ≤ n) (hl : Long b (cutoff b p) a r) :
    P.avg (discG n (cutoff b p) (a+1) r) ≤ (3/4)^p :=
  iterate_blocks (G := fun a r => P.avg (discG n (cutoff b p) a r)) hb
    (fun _ _ => P.avg_le fun _ _ => inverse_le _ _)
    (fun _ _ _ => discG_step hp hb (cutoff_ge _ _)) (Nat.succ_pos _) hr (hl.gap hb)

end
end FirstBatch.IV.ClockGrid
