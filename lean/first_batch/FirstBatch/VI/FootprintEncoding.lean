import FirstBatch.VI.SweepBits
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Definition 3.1. Exact encoding of the writable configuration

The four consecutive fields are the control, the shared head, the work
track and the address track. Integers use the tape's existing bit order.
No read-only bit or external trace is needed for a configuration.
-/

namespace FirstBatch.VI.Footprint
open Phase7B Phase7B.TapeMachine Phase6B.Shift
open Phase6B.Segments Phase6B.Eight

variable {m n w : ℕ}

/-- Fixed-width concatenation with the left field first. -/
def cat (x : Bits m) (y : Bits n) : Bits (m+n) :=
  Fin.addCases (motive := fun _ => Bool) x y

def fst (u : Bits (m+n)) : Bits m := fun i => u (i.castAdd n)
def snd (u : Bits (m+n)) : Bits n := fun i => u (i.natAdd m)

@[simp] theorem first_cat (x : Bits m) (y : Bits n) : fst (cat x y) = x := by
  funext i
  simp only [fst,cat,Fin.addCases_left]

@[simp] theorem second_cat (x : Bits m) (y : Bits n) : snd (cat x y) = y := by
  funext i
  simp only [snd,cat,Fin.addCases_right]

theorem cat_split (u : Bits (m+n)) : cat (fst u) (snd u) = u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.addCases_left _
  · exact Fin.addCases_right _

def field (i : Fin m) : Bits (Nat.clog 2 m) := Sweep.bin _ i.val

@[simp] theorem read_field (i : Fin m) : addressOf (field i) = i.val :=
  Sweep.binary (i.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem write_field (u : Bits (Nat.clog 2 m)) (hu : addressOf u < m) :
    field (⟨addressOf u,hu⟩ : Fin m) = u := by
  funext i
  exact (digit_test (addressOf u) i.val).symm.trans (digit_correct u i)

/-- Each finite index field has the least possible fixed bit width. -/
theorem optimal_field (m w : ℕ) :
    Nonempty (Fin m ↪ Bits w) ↔ Nat.clog 2 m ≤ w := by
  constructor
  · rintro ⟨e⟩
    apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
    simpa [Bits,Fintype.card_fun] using Fintype.card_le_of_injective e e.injective
  · intro h
    have hle := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mpr h
    refine ⟨⟨fun i => Sweep.bin w i.val,?_⟩⟩
    intro i j he
    exact Fin.ext ((Sweep.binary (i.isLt.trans_le hle)).symm.trans
      ((congrArg addressOf he).trans (Sweep.binary (j.isLt.trans_le hle))))

variable (A : Machine) (n : ℕ)

def controlBits := Nat.clog 2 (A.controls+1)
def headBits := Nat.clog 2 (A.W n)
def bits := controlBits A + (headBits A n + (A.W n + A.W n))

def encode (q : A.Config n) : Bits (bits A n) :=
  cat (field q.1) (cat (field q.2.1) (cat q.2.2.1 q.2.2.2))

def ctrl (u : Bits (bits A n)) : Bits (controlBits A) :=
  fst (m := controlBits A) (n := headBits A n + (A.W n + A.W n)) u
def pointer (u : Bits (bits A n)) : Bits (headBits A n) :=
  fst (m := headBits A n) (n := A.W n + A.W n)
    (snd (m := controlBits A) (n := headBits A n + (A.W n + A.W n)) u)
def tracks (u : Bits (bits A n)) : Bits (A.W n + A.W n) :=
  snd (m := headBits A n) (n := A.W n + A.W n)
    (snd (m := controlBits A) (n := headBits A n + (A.W n + A.W n)) u)
def work (u : Bits (bits A n)) : Bits (A.W n) := fst (tracks A n u)
def address (u : Bits (bits A n)) : Bits (A.W n) := snd (tracks A n u)

/-- Unused binary codes for indices are rejected, not folded together. -/
def decode (u : Bits (bits A n)) : Option (A.Config n) :=
  if hc : addressOf (ctrl A n u) < A.controls+1 then
    if hh : addressOf (pointer A n u) < A.W n then
      some (⟨_,hc⟩,⟨_,hh⟩,work A n u,address A n u)
    else none
  else none

theorem readback (q : A.Config n) :
    addressOf (ctrl A n (encode A n q)) = q.1.val ∧
    addressOf (pointer A n (encode A n q)) = q.2.1.val ∧
    work A n (encode A n q) = q.2.2.1 ∧
    address A n (encode A n q) = q.2.2.2 := by
  simp [ctrl,pointer,work,address,tracks,encode,controlBits,headBits]

@[simp] theorem decode_encode (q : A.Config n) : decode A n (encode A n q) = some q := by
  obtain ⟨hc,hh,hw,ha⟩ := readback A n q
  unfold decode
  rw [dif_pos (hc.trans_lt q.1.isLt),dif_pos (hh.trans_lt q.2.1.isLt)]
  exact congrArg some (Prod.ext (Fin.ext hc) (Prod.ext (Fin.ext hh) (Prod.ext hw ha)))

theorem decode_iff (u : Bits (bits A n)) (q : A.Config n) :
    decode A n u = some q ↔ encode A n q = u := by
  constructor
  · unfold decode
    split
    next hc =>
      split
      next hh =>
        intro he
        cases Option.some.inj he
        change cat (field (⟨_,hc⟩ : Fin (A.controls+1))) (cat (field (⟨_,hh⟩ : Fin (A.W n)))
          (cat (work A n u) (address A n u))) = _
        rw [write_field _ hc,write_field _ hh]
        unfold work address
        rw [cat_split]
        unfold tracks pointer ctrl
        rw [cat_split,cat_split]
      next => simp
    next => simp
  · rintro rfl
    exact decode_encode A n q

theorem encode_injective : Function.Injective (encode A n) := by
  intro q r e
  exact Option.some.inj ((decode_encode A n q).symm.trans
    ((congrArg (decode A n) e).trans (decode_encode A n r)))

def embedding : A.Config n ↪ Bits (bits A n) := ⟨encode A n,encode_injective A n⟩

end FirstBatch.VI.Footprint
