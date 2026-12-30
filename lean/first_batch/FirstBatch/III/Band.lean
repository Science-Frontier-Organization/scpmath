import FirstBatch.III.Adjacent

/-! # Elementary real interval operations with an arithmetic cost counter

A comparison selecting a min or a max counts as one operation. The
algorithm also counts real additions, subtractions and sign changes.
A band with lower endpoint above the upper endpoint denotes the empty set. -/

noncomputable section
namespace FirstBatch.III.Adjacent

/-- The result of a computation, paired with the number of elementary
real operations used to produce it. -/
structure Meter (α : Type) where
  val : α
  work : ℕ

instance : Monad Meter where
  pure x := ⟨x,0⟩
  bind x f := let y := f x.val; ⟨y.val,x.work + y.work⟩

def op {α : Type} (x : α) : Meter α := ⟨x,1⟩

structure Band where
  lo : ℝ
  hi : ℝ

namespace Band

def has (J : Band) (x : ℝ) := J.lo ≤ x ∧ x ≤ J.hi

def empty : Band := ⟨1,0⟩

theorem has_nonempty {J : Band} {x : ℝ} (h : J.has x) : J.lo ≤ J.hi := h.1.trans h.2

theorem empty_has (x : ℝ) : ¬empty.has x := fun h => not_le.mpr zero_lt_one (has_nonempty h)

def make (s t : ℝ) : Meter Band := do
  let l ← op (s-t)
  let neg ← op (-l)
  let lo ← op (max l neg)
  let u ← op (s+t)
  let v ← op (2-u)
  let hi ← op (min u v)
  pure ⟨lo,hi⟩

theorem make_work (s t : ℝ) : (make s t).work = 6 := rfl

theorem make_has (s t x : ℝ) : (make s t).val.has x ↔ x ∈ interval s t := by
  change max (s-t) (-(s-t)) ≤ x ∧ x ≤ min (s+t) (2-(s+t)) ↔ _
  rw [max_le_iff,neg_sub,← sub_sub,le_min_iff,interval_iff,and_assoc]

def forward (A D J : Band) : Meter Band := do
  let a ← op (decide (A.lo ≤ A.hi))
  let d ← op (decide (D.lo ≤ D.hi))
  let l ← op (A.lo - D.hi)
  let u ← op (A.hi - D.lo)
  let lo ← op (max J.lo l)
  let hi ← op (min J.hi u)
  pure (if a && d then ⟨lo,hi⟩ else empty)

def backward (A D B : Band) : Meter Band := do
  let b ← op (decide (B.lo ≤ B.hi))
  let d ← op (decide (D.lo ≤ D.hi))
  let l ← op (B.lo + D.lo)
  let u ← op (B.hi + D.hi)
  let lo ← op (max A.lo l)
  let hi ← op (min A.hi u)
  pure (if b && d then ⟨lo,hi⟩ else empty)

theorem forward_work (A D J : Band) : (forward A D J).work = 6 := rfl
theorem backward_work (A D B : Band) : (backward A D B).work = 6 := rfl

theorem forward_has (A D J : Band) (y : ℝ) :
    (forward A D J).val.has y ↔ J.has y ∧ ∃ x, A.has x ∧ D.has (x-y) := by
  change (if decide (A.lo ≤ A.hi) && decide (D.lo ≤ D.hi) then
    Band.mk (max J.lo (A.lo-D.hi)) (min J.hi (A.hi-D.lo)) else empty).has y ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  next h =>
    unfold has
    rw [max_le_iff,le_min_iff]
    obtain ⟨ha,hd⟩ := h
    constructor
    · rintro ⟨⟨hl,h₁⟩,hu,h₂⟩
      refine ⟨⟨hl,hu⟩,max A.lo (y+D.lo),?_,?_⟩
      · exact ⟨le_max_left .., max_le ha (by linarith)⟩
      · refine ⟨by linarith [le_max_right A.lo (y+D.lo)],?_⟩
        have : max A.lo (y+D.lo) ≤ y+D.hi := max_le
          (by linarith) (by linarith)
        linarith
    · rintro ⟨⟨hl,hu⟩,x,⟨ha,hb⟩,hc,hd⟩
      exact ⟨⟨hl,by linarith⟩,hu,by linarith⟩
  next h =>
    exact ⟨fun hy => False.elim (empty_has y hy), fun ⟨_,_,ha,hd⟩ =>
      False.elim (h ⟨has_nonempty ha,has_nonempty hd⟩)⟩

theorem backward_has (A D B : Band) (x : ℝ) :
    (backward A D B).val.has x ↔ A.has x ∧ ∃ y, B.has y ∧ D.has (x-y) := by
  change (if decide (B.lo ≤ B.hi) && decide (D.lo ≤ D.hi) then
    Band.mk (max A.lo (B.lo+D.lo)) (min A.hi (B.hi+D.hi)) else empty).has x ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  next h =>
    unfold has
    rw [max_le_iff,le_min_iff]
    obtain ⟨hb,hd⟩ := h
    constructor
    · rintro ⟨⟨hl,h₁⟩,hu,h₂⟩
      refine ⟨⟨hl,hu⟩,max B.lo (x-D.hi),?_,?_⟩
      · exact ⟨le_max_left .., max_le hb (by linarith)⟩
      · refine ⟨?_,by linarith [le_max_right B.lo (x-D.hi)]⟩
        have : max B.lo (x-D.hi) ≤ x-D.lo := max_le (by linarith) (by linarith)
        linarith
    · rintro ⟨⟨hl,hu⟩,y,⟨ha,hb⟩,hc,hd⟩
      exact ⟨⟨hl,by linarith⟩,hu,by linarith⟩
  next h =>
    exact ⟨fun hx => False.elim (empty_has x hx), fun ⟨_,_,hb,hd⟩ =>
      False.elim (h ⟨has_nonempty hb,has_nonempty hd⟩)⟩

end Band
end FirstBatch.III.Adjacent
