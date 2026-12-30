import FirstBatch.IV.BoxPrefix
import FirstBatch.IV.WindowRemoval
import FirstBatch.IV.PPPMatchWindow

/-! # Counts in the off-diagonal short rectangles -/

open Finset
open scoped Classical

namespace FirstBatch.IV.Boxes
noncomputable section
open Poisson Windows ClockGrid

variable {b n i j : ℕ} {R : ℝ} {r : ℕ × ℕ} {x : Sample b} {S : Cloud} {y : Plane}

def dKey (x : Sample b) (s : ℕ × Fin b) := (s.1+1,(x s).val)

def cKey (b : ℕ) (y : Plane) := (Marked.locate b y.2,Marked.locate b y.1)

def dShort (x : Sample b) (n : ℕ) (R : ℝ) :=
  (slots b n).filter (fun s => dKey x s ∈ Marked.pairs b n R)

def cShort (S : Cloud) (b n : ℕ) (R : ℝ) :=
  S.filter (fun y => y ∈ Marked.region b n R)

lemma located (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    inCell b (Marked.locate b u) u := by
  let i := Marked.locate b u
  have hg : 0 < 4*(b:ℝ) := by positivity
  have h₁ : (i:ℝ) * (4*(b:ℝ)) ≤ u^2 :=
    (le_div_iff₀ hg).mp (Nat.floor_le (by positivity))
  have h₂ : u^2 < ((i:ℝ)+1) * (4*(b:ℝ)) :=
    (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
  have h₃ := clock_sq b i
  have h₄ := clock_sq b (i+1)
  rw [Nat.cast_succ] at h₄
  change clock b i ≤ u ∧ u < clock b (i+1)
  constructor
  · nlinarith [clock_nonneg b i]
  · nlinarith [clock_nonneg b (i+1)]

lemma key_box (hb : 0 < b) (hy : y ∈ Marked.box b r.1 r.2) :
    cKey b y = r := Prod.ext (Marked.locate_cell hb hy.2) (Marked.locate_cell hb hy.1)

lemma box_at_key (hb : 0 < b) (hy : 0 ≤ y.1) (hz : y.1 < y.2) :
    y ∈ Marked.box b (cKey b y).1 (cKey b y).2 :=
  ⟨located hb hy,located hb (hy.trans hz.le)⟩

lemma dkey_mem (s) (hs : s ∈ dShort x n R) : dKey x s ∈ Marked.pairs b n R :=
  (mem_filter.mp hs).2

lemma ckey_mem (hb : 0 < b) (y) (hy : y ∈ cShort S b n R) :
    cKey b y ∈ Marked.pairs b n R := by
  obtain ⟨r,hr,he⟩ := Set.mem_iUnion₂.mp (mem_filter.mp hy).2
  exact (key_box hb he).symm ▸ hr

lemma ckey_box (hb : 0 < b) (hy : y ∈ cShort S b n R) :
    y ∈ Marked.box b (cKey b y).1 (cKey b y).2 := by
  obtain ⟨ha,hc,_⟩ := Marked.region_valid (mem_filter.mp hy).2
  exact box_at_key hb ha hc

lemma dbucket (x : Sample b) (hr : r ∈ Marked.pairs b n R) :
    count (dKey x) (dShort x n R) r = Marked.dCount x n r := by
  have he : bucket (dKey x) (dShort x n R) r =
      (slots b n).filter (fun s => (s.1+1,(x s).val) = r) := by
    ext s
    simp only [bucket,mem_filter,dShort]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,(show dKey x s = r from h.2).symm ▸ hr⟩,h.2⟩⟩
  rw [count,he]
  rfl

lemma cbucket (hb : 0 < b) (S : Cloud) (hr : r ∈ Marked.pairs b n R) :
    count (cKey b) (cShort S b n R) r = countIn (Marked.box b r.1 r.2) S := by
  have he : bucket (cKey b) (cShort S b n R) r =
      S.filter (fun y => y ∈ Marked.box b r.1 r.2) := by
    ext y
    rw [bucket,mem_filter,mem_filter]
    constructor
    · rintro ⟨hy,rfl⟩
      exact ⟨(mem_filter.mp hy).1,ckey_box hb hy⟩
    · rintro ⟨hy,he⟩
      exact ⟨mem_filter.mpr ⟨hy,Set.mem_iUnion₂.mpr ⟨r,hr,he⟩⟩,key_box hb he⟩
  rw [count,he]
  rfl

lemma variation_eq (hb : 0 < b) (x : Sample b) (S : Cloud) (n : ℕ) (R : ℝ) :
    variation (dKey x) (cKey b) (dShort x n R) (cShort S b n R) (Marked.pairs b n R) =
      Marked.mismatch x S n R :=
  sum_congr rfl fun r hr => by rw [dbucket x hr,cbucket hb S hr]

end
end FirstBatch.IV.Boxes
