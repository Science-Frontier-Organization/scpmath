import FirstBatch.VI.ClockTraceReplay
import FirstBatch.VI.Footprint

/-!
# Space and time of the auxiliary track

The width is the usual tape span with a fixed multiplier. The extra
control has four modes, the head is encoded in ⌈log₂ w⌉ bits, and w bits
are charged for the actual counter cells. We also reserve an optional
one-bit rejection flag for the convention in ClockTraceReject.
-/

namespace FirstBatch.VI.ClockTrace
open Phase7B Phase7B.TapeMachine Phase6B.Shift Phase6B.Segments Phase6B.Eight
open Footprint Real

variable {m n w : ℕ}

def modeBits : Mode → Bits 2
  | .ready => fun _ => false
  | .scan b => cat (m:=1) (n:=1) (fun _ => true) (fun _ => b)
  | .back => cat (m:=1) (n:=1) (fun _ => false) (fun _ => true)

theorem mode_injective : Function.Injective modeBits := by
  intro a b e
  have h₀ := congrFun e 0
  have h₁ := congrFun e 1
  cases a <;> cases b <;> first | rfl | contradiction |
    (rename_i u v; exact congrArg Mode.scan (show u = v from h₁))

theorem cat_inj {a b : Bits m} {u v : Bits n} (e : cat a u = cat b v) :
    a = b ∧ u = v := by
  have h := congrArg (fst (m:=m) (n:=n)) e
  have k := congrArg (snd (m:=m) (n:=n)) e
  simp only [first_cat,second_cat] at h k
  exact ⟨h,k⟩

def charge (w : ℕ) := 2 + (Nat.clog 2 w + w)

def clockCode (c : Clock w) : Bits (charge w) :=
  cat (modeBits c.mode) (cat (field c.head) c.word)

theorem clock_injective : Function.Injective (clockCode (w:=w)) := by
  rintro ⟨a,i,u⟩ ⟨b,j,v⟩ e
  obtain ⟨em,et⟩ := cat_inj e
  obtain ⟨eh,ew⟩ := cat_inj et
  have he : i.val = j.val :=
    (read_field i).symm.trans ((congrArg addressOf eh).trans (read_field j))
  cases mode_injective em
  cases Fin.ext he
  cases ew
  rfl

variable (A : Machine) (n : ℕ)

def width := span (coefficient A) n
theorem positive : 0 < width A n := span_pos _ _

theorem fits : (liftPool (A.pool n)).length ≤ 2^(width A n) := by
  rw [(enumeration A n).1]
  refine (graph_limit A n).trans ?_
  unfold width span
  rw [Nat.mul_comm,Nat.pow_mul]
  apply Nat.pow_le_pow_left
  exact ((Nat.log2_lt (by omega : n+2 ≠ 0)).mp
    (Nat.lt_succ_self (Nat.log2 (n+2)))).le

theorem fits_old : (A.pool n).length ≤ 2^(width A n) := by
  have e := fits A n
  rw [pool_len] at e
  exact Nat.le_of_succ_le e

def total := bits A n + charge (width A n)
def constant := coefficient A + 4*(coefficient A + 1) + 3

def pack (v : A.Config n × Clock (width A n)) : Bits (total A n) :=
  cat (encode A n v.1) (clockCode v.2)

theorem pack_injective : Function.Injective (pack A n) := by
  intro v z e
  obtain ⟨g,t⟩ := cat_inj e
  exact Prod.ext (encode_injective A n g) (clock_injective t)

/-- With a rejecting sink, the clock continues to hold its own bits. -/
def packReject (v : Option (A.Config n) × Clock (width A n)) : Bits (1+total A n) :=
  cat (m:=1) (fun _ => v.1.isSome) (pack A n (v.1.getD (A.start n),v.2))

theorem packReject_injective : Function.Injective (packReject A n) := by
  rintro ⟨q,c⟩ ⟨r,d⟩ e
  obtain ⟨g,t⟩ := cat_inj e
  have eq := pack_injective A n t
  have same := congrFun g 0
  cases q <;> cases r <;> simp_all only [Option.isSome_none,Option.isSome_some,
    Option.getD_none,Option.getD_some,Prod.mk.injEq,Option.some.injEq,Bool.false_eq_true,
    Bool.true_eq_false,false_and,and_false,true_and]

theorem width_bound :
    (width A n:ℝ) ≤ 2 * ((coefficient A:ℝ)+1) * logb 2 ((n:ℝ)+2) := by
  exact track_bound { A with multiplier := coefficient A } n

theorem space :
    ((1+total A n:ℕ):ℝ) ≤ constant A * logb 2 ((n:ℝ)+2) := by
  have e : Nat.clog 2 (width A n) ≤ width A n :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp Nat.lt_two_pow_self.le
  have head : (Nat.clog 2 (width A n):ℝ) ≤ width A n := by exact_mod_cast e
  unfold constant total charge
  push_cast
  linarith only [head,width_bound A n,bits_bound A n,(log_bounds n).1]

theorem space_old : (total A n:ℝ) ≤ constant A * logb 2 ((n:ℝ)+2) := by
  have b := space A n
  push_cast at b
  linarith

theorem polynomial_steps :
    2^width A n * (2*width A n+1) ≤ (n+2)^(4*(coefficient A+1)+1) := by
  have h := Nat.lt_two_pow_self (n:=width A n)
  have k : 2*width A n+1 ≤ 2^(width A n+1) := by rw [Nat.pow_succ]; omega
  refine (Nat.mul_le_mul_left _ k).trans ?_
  rw [← Nat.pow_add]
  apply pow_bound
  push_cast
  linarith only [width_bound A n,(log_bounds n).1]

end FirstBatch.VI.ClockTrace
