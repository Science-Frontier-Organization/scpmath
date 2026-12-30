import FirstBatch.I.Upper
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finite.Card

/-!
# I, §2.1 — from ordinary bit strings to the shift predicate

The bit numbering is shared with the archived uniform verifier. Bit 0
is the parity bit, the data are at 1 through m, then come p padding
bits and the D rows in row-major order. No row type or promise is part
of the binary input. The first threshold is 2M+1, exactly as in paper I.
-/

namespace FirstBatch.I.Flat
open Phase6B Phase6B.Semantic Phase6B.Boolean Phase6B.Ports Phase6B.Explicit
open Phase6B.Shift Phase6B.Seeds Phase6B.Windows Phase6B.Frequency Phase6B.Mix
open Phase7B
noncomputable section

variable {m l d n u p : ℕ}

def positions (e : lengthN u p = n) : Inputs u p ≃ Fin n where
  toFun := number e
  invFun := decode e
  left_inv := fun i => num_inj e _ _ (code_back e (number e i))
  right_inv := code_back e

def binary (e : lengthN u p = n) : Word (Inputs u p) ≃ Tape n where
  toFun := wordOf e
  invFun := asPorts u p
  left_inv := unflatten e
  right_inv := flatten e

theorem binary_iff (hn : 2*step+1 ≤ n) (hp : p < step) (e : lengthN u p = n)
    (w : Word (Inputs u p)) : f n (wordOf e w) ↔ target w := by
  obtain ⟨a,b⟩ := quotient hp e
  rw [large hn,a,b,unflatten]

theorem target_iff (hn : 2*step+1 ≤ n) (hp : p < step) (e : lengthN u p = n)
    (x : Tape n) : f n x ↔ target (asPorts u p x) := by
  obtain ⟨a,b⟩ := quotient hp e
  rw [large hn,a,b]

theorem parity_perm {A : Type} {s t : List A} (g : s.Perm t) (x : A → Bool) :
    parity s x = parity t x := by
  induction g with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun y => _ ^^ y) ih
  | swap a b w =>
    change (x b ^^ (x a ^^ parity w x)) = (x a ^^ (x b ^^ parity w x))
    rw [← Bool.xor_assoc,Bool.xor_comm (x b),Bool.xor_assoc]
  | trans _ _ h k => exact h.trans k

theorem exhaustive (e : lengthN u p = n) :
    ((coords (width u) degreeN (4*u) p).map (number e)).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup ((distinct ..).map (positions e).injective)
    (List.nodup_finRange _)).mpr
  intro i
  obtain ⟨j,h⟩ := num_onto e i
  exact iff_of_true (List.mem_map.mpr ⟨j,Ports.full _,h⟩) (List.mem_finRange i)

theorem flat_parity (e : lengthN u p = n) (x : Tape n) :
    parity (List.finRange n) x =
      parity (coords (width u) degreeN (4*u) p) (asPorts u p x) := by
  rw [← parity_perm (exhaustive e) x,parity_map]
  congr 1
  funext i
  have h : addr i < n := (number e i).isLt
  simp only [asPorts,Phase7B.bits,dif_pos h]
  rfl

theorem parity_condition (w : Instance m d l p) :
    parity (coords m d l p) w = false ↔ parity (List.finRange m) (data w) = sealBit w := by
  have e : parity (rows m d l p) w =
      parity (List.finRange d) (fun j => parity (List.finRange (l+d*m)) (coeffs w j)) := by
    rw [rows,parity_flat]
    congr 1
    funext j
    rw [parity_map]
    rfl
  unfold coords
  change (w .seal ^^ parity _ w) = false ↔ _
  rw [parity_append,parity_append,e,parity_map,parity_map]
  change (w .seal ^^ (parity (List.finRange m) (data w) ^^ offset (coeffs w) (padding w))) =
    false ↔ _ = (w .seal ^^ offset (coeffs w) (padding w))
  cases w .seal <;> cases parity (List.finRange m) (data w) <;>
    cases offset (coeffs w) (padding w) <;> decide

/-- Formula (2), directly as an XOR of selected translates. -/
def shift (x : Bits m) (s : Seq) : Seq :=
  fun t => parity (List.finRange m) (fun i => x i && s (t+i.val))

theorem act_parity (r : ℕ) (x s : Seq) (t : ℕ) :
    act r x s t = parity (List.finRange r) (fun i => x i.val && s (t+i.val)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [act,List.finRange_succ_last,parity_append,parity_map]
    change (act r x s t ^^ (x r && s (t+r))) = (_ ^^ ((x r && s (t+r)) ^^ false))
    rw [ih,Bool.xor_false]
    rfl

theorem shift_eq (x : Bits m) : shift x = act m (pad x) := by
  funext s t
  rw [act_parity]
  simp [shift,pad]

def sumRows (w : List Seq) := w.foldr plus nilS

theorem shift_sum (x : Bits m) (w : List Seq) :
    shift x (sumRows w) = sumRows (w.map (shift x)) := by
  rw [shift_eq]
  induction w with
  | nil => exact act_nil _ _
  | cons s w ih =>
    change act m (pad x) (plus s (sumRows w)) = plus _ (sumRows _)
    rw [act_plus,ih]

theorem expansion (x : Bits m) (a : Fin d → Seq) :
    horner x (List.ofFn a) =
      sumRows (List.ofFn (fun i => (shift x)^[i.val] (a i))) := by
  induction d with
  | zero => simp [sumRows,horner]
  | succ d ih =>
    rw [List.ofFn_succ,horner,List.ofFn_succ,ih,← shift_eq,shift_sum,List.map_ofFn]
    change plus _ (sumRows _) = plus (a 0) (sumRows _)
    apply congrArg (plus (a 0))
    apply congrArg sumRows
    apply congrArg (List.ofFn (n := d))
    funext i
    exact (Function.iterate_succ_apply' (shift x) i.val (a i.succ)).symm

theorem sumRows_eval (a : Fin d → Seq) (t : ℕ) :
    sumRows (List.ofFn a) t = parity (List.finRange d) (fun i => a i t) := by
  rw [List.ofFn_eq_map]
  generalize List.finRange d = w
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (a i t ^^ sumRows (w.map a) t) = (a i t ^^ parity w _)
    rw [ih]

theorem polynomial (a : Seed m d l) (x : Bits m) :
    raw a x ↔ ∀ i : Fin l, parity (List.finRange d)
      (fun j => (shift x)^[j.val] (pad (a j)) i.val) = false := by
  unfold raw sample table
  rw [expansion]
  apply Iff.trans funext_iff
  apply forall_congr'
  intro i
  rw [cut,sumRows_eval]
  rfl

def payload (u : ℕ) (x : Tape n) : Bits (width u) := fun i => bits x (1+i.val)

def rowsOf (u p : ℕ) (x : Tape n) : Seed (width u) degreeN (4*u) :=
  fun j i => bits x (1 + width u + p + ((4*u + degreeN*width u) * j.val + i.val))

/-- Formula (3) at every one of the ℓ checked output coordinates. -/
def vanishes (u p : ℕ) (x : Tape n) : Prop :=
  ∀ i : Fin (4*u), parity (List.finRange degreeN)
    (fun j => (shift (payload u x))^[j.val] (pad (rowsOf u p x j)) i.val) = false

/-- The entire specification, including all lengths below 2M+1 and n = 0. -/
theorem specification (x : Tape n) :
    f n x ↔ parity (List.finRange n) x = false ∧
      (2*step+1 ≤ n → vanishes (units n) (extra n) x) := by
  by_cases hn : 2*step+1 ≤ n
  · obtain ⟨_,_,e⟩ := exact_layout hn
    rw [large hn,flat_parity e,parity_condition,imp_iff_right hn]
    unfold target slice
    rw [polynomial,and_comm]
    rfl
  · simp only [short (Nat.lt_of_not_le hn),hn,false_implies,and_true]

theorem sensitive_all (n : ℕ) : Sensitive (f n) := by
  intro x y hx hy j h
  exact parity_sensitive _ (List.nodup_finRange _) j (List.mem_finRange _) x y h
    (((specification x).mp hx).1.trans ((specification y).mp hy).1.symm)

end
end FirstBatch.I.Flat
