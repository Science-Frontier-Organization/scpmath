import FirstBatch.VI.TwoWay
import FirstBatch.VI.FootprintSpace

/-! # Space accounting for both heads and the four binary tracks. -/
namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.TapeMachine Phase6B.Shift
open Footprint
noncomputable section

variable {Q : Type} [Finite Q] (M : TM Q) (n : ℕ)

def width : ℕ :=
  let w := span M.multiplier n
  Nat.clog 2 (Nat.card Q) + (Nat.clog 2 w + (Nat.clog 2 (n+1) + (w + (w + (w + w)))))

def code (s : M.State n) : Bits (width M n) :=
  cat (field (Finite.equivFin Q s.ctrl)) (cat (field s.head) (cat (field s.pos)
    (cat s.work (cat s.addr (cat s.mark s.count)))))

theorem cat_left {a b : ℕ} {u x : Bits a} {v y : Bits b} (h : cat u v = cat x y) : u = x := by
  simpa only [first_cat] using congrArg (Footprint.fst (n:=b)) h

theorem cat_right {a b : ℕ} {u x : Bits a} {v y : Bits b} (h : cat u v = cat x y) : v = y := by
  simpa only [second_cat] using congrArg (Footprint.snd (m:=a)) h

theorem field_inj {m : ℕ} {u v : Fin m} (h : field u = field v) : u = v :=
  Fin.ext (by simpa only [read_field] using congrArg addressOf h)

theorem code_inj : Function.Injective (code M n) := by
  rintro ⟨q,i,w,a,r,d,p⟩ ⟨q',i',w',a',r',d',p'⟩ h
  unfold code at h
  have hq : q = q' := (Finite.equivFin Q).injective (field_inj (cat_left h))
  have b := cat_right h
  have hi : i = i' := field_inj (cat_left b)
  have c := cat_right b
  have hp : p = p' := field_inj (cat_left c)
  have f := cat_right c
  have hw : w = w' := cat_left f
  have g := cat_right f
  have ha : a = a' := cat_left g
  have hr : r = r' := cat_left (cat_right g)
  have hd : d = d' := cat_right (cat_right g)
  subst q' i' p' w' a' r' d'
  rfl

omit [Finite Q] in
theorem count_bound :
    width M n ≤ Nat.clog 2 (Nat.card Q) + 6 * span M.multiplier n := by
  have h : Nat.clog 2 (span M.multiplier n) ≤ span M.multiplier n :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp Nat.lt_two_pow_self.le
  have t : Nat.clog 2 (n+1) ≤ span M.multiplier n :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (address_room ..)
  unfold width
  dsimp
  omega

/-- An injective encoding including even the read-only input head's
position, with a constant independent of the length. -/
theorem space :
    Function.Injective (code M n) ∧
    (width M n : ℝ) ≤ (Nat.clog 2 (Nat.card Q) + 12*(M.multiplier+1) : ℝ) *
      Real.logb 2 ((n:ℝ)+2) := by
  refine ⟨code_inj ..,?_⟩
  have h := Footprint.track_bound (⟨0,M.multiplier,[],[]⟩ : Machine) n
  change (span M.multiplier n : ℝ) ≤ 2 * (M.multiplier+1:ℝ) * _ at h
  have c := mul_le_mul_of_nonneg_left (log_bounds n).1
    (Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 (Nat.card Q)))
  have b := Nat.cast_le (α:=ℝ) |>.mpr (count_bound M n)
  push_cast at b
  linarith only [h,b,c]

#print axioms space
end
end FirstBatch.VI.Textbook.TM
