import FirstBatch.IV.BoxRows

/-! # The retained short rectangles are exactly the cut prefix families -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Boxes
noncomputable section
open Poisson Windows ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {ω : Ω} {b n m : ℕ} {R : ℝ} {y : Plane}

def dRemove (x : Sample b) (m : ℕ) (R : ℝ) :=
  (slots b m).filter (Windows.discLong x R)

def cRemove (S : Cloud) (b : ℕ) (R : ℝ) :=
  S.filter (cloudLong b R)

def diagonals (S : Cloud) (b : ℕ) :=
  S.filter (diagonal b)

lemma d_cut (x : Sample b) (hm : m ≤ n) (R : ℝ) :
    slots b m \ dRemove x m R = past (Prod.fst ∘ dKey x) m (dShort x n R) := by
  ext s
  have h₀ : (x s).val < s.1+1 := (x s).isLt
  have hm' (k : ℕ) : s ∈ slots b k ↔ s.1 < k := mem_slots _ _ _
  simp only [mem_sdiff,dRemove,mem_filter,Windows.discLong,Long,past,dShort,Marked.pair_mem,
    dKey,Function.comp_apply,mem_Icc,admissible,mem_range,hm',h₀,true_and]
  constructor
  · rintro ⟨hs,he⟩
    exact ⟨⟨hs.trans_le hm,⟨Nat.succ_pos _,hs.trans_le hm⟩,
      le_of_not_gt (fun h => he ⟨hs,h⟩)⟩,hs⟩
  · rintro ⟨⟨_,_,ht⟩,hs⟩
    exact ⟨hs,fun h => not_lt_of_ge ht h.2⟩

lemma end_before (hb : 0 < b) (hy : 0 ≤ y.1) (hp : y.1 < y.2) :
    (cKey b y).1 ≤ m ↔ y.2 < clock b (m+1) := by
  have hh := (box_at_key hb hy hp).2
  constructor
  · exact fun h => hh.2.trans_le (clock_mono b (Nat.succ_le_succ h))
  · exact fun h => Nat.le_of_lt_succ ((clock_strict hb).lt_iff_lt.mp (hh.1.trans_lt h))

lemma short_region (hb : 0 < b) (hy : 0 ≤ y.1) (hp : y.1 < y.2)
    (hm : (cKey b y).1 ≤ n) :
    y ∈ Marked.region b n R ↔ ¬ cloudLong b R y ∧ ¬ diagonal b y := by
  have hx := box_at_key hb hy hp
  have he : y ∈ Marked.region b n R ↔ cKey b y ∈ Marked.pairs b n R := by
    constructor
    · intro h
      obtain ⟨r,hr,hr'⟩ := Set.mem_iUnion₂.mp h
      exact (key_box hb hr').symm ▸ hr
    · exact fun h => Set.mem_iUnion₂.mpr ⟨_,h,hx⟩
  rw [he]
  constructor
  · intro hr
    have hl := Marked.pair_lt hr
    have hu := (mem_filter.mp (Marked.pair_mem.mp hr).2).2
    constructor
    · rintro ⟨i,j,hi,hj,h⟩
      have he₁ : (cKey b y).2 = i := Marked.locate_cell hb hi
      have he₂ : (cKey b y).1 = j := Marked.locate_cell hb hj
      rw [he₁,he₂] at hu
      exact (not_lt_of_ge hu) h.2
    · rintro ⟨i,hi,hj⟩
      have he₁ : (cKey b y).2 = i := Marked.locate_cell hb hi
      have he₂ : (cKey b y).1 = i := Marked.locate_cell hb hj
      exact hl.ne (he₁.trans he₂.symm)
  · rintro ⟨hl,hd⟩
    have h₁ : (cKey b y).2 ≤ (cKey b y).1 :=
      le_of_not_gt fun h => hp.asymm (inCell_lt hx.2 hx.1 h)
    have h₂ : (cKey b y).2 < (cKey b y).1 := by
      refine lt_of_le_of_ne h₁ (fun he => hd ⟨_,hx.1,?_⟩)
      rw [he]
      exact hx.2
    exact Marked.pair_mem.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _ |>.trans_lt h₂,hm⟩,
      mem_filter.mpr ⟨mem_range.mpr h₂,
        le_of_not_gt (fun h => hl ⟨_,_,hx.1,hx.2,h₂,h⟩)⟩⟩

lemma c_cut (hb : 0 < b) (hc : coherent A ω) (hm : m ≤ n)
    (hclear : clearAt (A (horizon b n) ω) (clock b (m+1))) (R : ℝ) :
    let S := cloudPrefix A b m ω
    let T := S \ cRemove S b R
    T \ diagonals T b =
      past (Prod.fst ∘ cKey b) m (cShort (A (horizon b n) ω) b n R) := by
  have ht : clock b (m+1) < horizon b n :=
    (clock_mono b (Nat.succ_le_succ hm)).trans_lt (by linarith [horizon_ge b n])
  have hs : cloudPrefix A b m ω =
      windowPoints 0 (clock b (m+1)) (A (horizon b n) ω) :=
    window_consistent hc ht 0
  dsimp only
  rw [hs]
  ext y
  simp only [mem_sdiff,diagonals,cRemove,mem_filter,windowPoints,past,cShort,Function.comp_apply]
  constructor
  · rintro ⟨⟨⟨ha,hy,hp,hu⟩,hl⟩,hd⟩
    have hm' := (end_before hb hy hp).mpr (lt_of_le_of_ne hu (hclear y ha).2)
    have he := short_region (R := R) hb hy hp (hm'.trans hm)
    exact ⟨⟨ha,he.mpr ⟨fun h => hl ⟨⟨ha,hy,hp,hu⟩,h⟩,
      fun h => hd ⟨⟨⟨ha,hy,hp,hu⟩,hl⟩,h⟩⟩⟩,hm'⟩
  · rintro ⟨⟨ha,hr⟩,hm'⟩
    obtain ⟨hy,hp,_⟩ := Marked.region_valid hr
    have he := (short_region hb hy hp (hm'.trans hm)).mp hr
    exact ⟨⟨⟨ha,hy,hp,((end_before hb hy hp).mp hm').le⟩,fun h => he.1 h.2⟩,
      fun h => he.2 h.2⟩

end
end FirstBatch.IV.Boxes
