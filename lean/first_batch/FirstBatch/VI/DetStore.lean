import FirstBatch.VI.DetOneWay

/-!
# VI §6.5 — storing a logarithmic prefix

The low m digits of one ordinary natural-number register hold the input
prefix. An auxiliary counter doubles from 1 until it reaches the power
needed to read a stored bit. No variable exponentiation is added to the
term language. This file supplies the arithmetic and state encoding.
-/

namespace FirstBatch.VI.Store
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Order

variable {n m i j d q u p z : Nat} {x : Tape n} {A : Loop} {P : Program}

def packed (x : Tape n) : Nat → Nat
  | 0 => 0
  | i+1 => packed x i + 2^i * (bits x i).toNat

theorem packed_lt (x : Tape n) (i : Nat) : packed x i < 2^i := by
  induction i with
  | zero => simp [packed]
  | succ i ih =>
    rw [packed,Nat.pow_succ]
    cases bits x i <;> simp <;> omega

theorem digit_of_packed (x : Tape n) (hi : i < m) :
    packed x m / 2^i % 2 = (bits x i).toNat := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [packed]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (packed_lt ..),Nat.zero_add]
      cases bits x i <;> rfl
    · have e : 2^m * (bits x m).toNat = 2^i * (2 * (2^(m-(i+1)) * (bits x m).toNat)) := by
        rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_succ,← Nat.pow_add,Nat.add_sub_of_le h]
      rw [e,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.add_mul_mod_self_left,ih h]

def savedBit (m z a p : Nat) := if a < m then decide (z / p % 2 = 1) else false

theorem read_packed (x : Tape n) (m a : Nat) :
    savedBit m (packed x m) a (2^(min a m)) = bits (window m x) a := by
  by_cases h : a < m
  · rw [savedBit,if_pos h,Nat.min_eq_left (Nat.le_of_lt h),digit_of_packed x h]
    have e : bits (window m x) a = bits x a := dif_pos h
    rw [e]
    cases bits x a <;> rfl
  · simp [savedBit,bits,h]

/-- The increasing query list 0, ..., m-1 at physical length n. -/
def addresses (le : m ≤ n) := List.ofFn (fun i : Fin m => i.castLE le)

theorem increasing (le : m ≤ n) : Increasing (addresses le) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  simp only [addresses,List.getElem_ofFn,Fin.coe_castLE]
  exact ij

theorem cost_zero (le : m ≤ n) : cost (addresses le) = 0 :=
  (zero_cost _).mpr ((increasing le).imp fun h e => Nat.ne_of_lt h (congrArg Fin.val e))

theorem addresses_step (le : m ≤ n) (hi : i < m) :
    (addresses le).drop i = ⟨i,Nat.lt_of_lt_of_le hi le⟩ :: (addresses le).drop (i+1) := by
  have a : i < (addresses le).length := by simpa [addresses]
  rw [List.drop_eq_getElem_cons a]
  simp only [addresses,List.getElem_ofFn]
  rfl

/-- Radix for four low digits. The high digit holds a tagged original
state, with zero reserved for loading. Out-of-range high digits are
never silently reduced modulo the radix. -/
def radix (d n : Nat) := (n+2)^d + n + 1

def slot (A : Loop) (d n m z u j p : Nat) :=
  let b := radix d n
  Sim.zone A n + (b * (b * (b * (b*u + p) + j) + z) + m)

def load (A : Loop) (d n m z j p : Nat) := slot A d n m z 0 j p

def run (A : Loop) (d n m z q j p : Nat) := slot A d n m z (q+1) j p

def entry (A : Loop) (d n m z q : Nat) :=
  if live q then run A d n m z q 0 1 else q

def peak (A : Loop) (d : Nat) (P : Program) (n : Nat) :=
  Sim.zone A n + radix d n ^ 4 * (P.cap n + 1)

theorem space (A : Loop) (d : Nat) (P : Program) :
    ∃ e, ∀ n, peak A d P n ≤ (n+2)^(e+2) := by
  have z : Length (Sim.zone A) := A.space_term.add (Num.k 3)
  have b : Length (radix d) := (((len.add (Num.k 2)).pow d).add len).add (Num.k 1)
  have h : Length (peak A d P) := z.add ((b.pow 4).mul ((Num.cap P len).add (Num.k 1)))
  obtain ⟨e,h⟩ := h.poly
  exact ⟨e,fun n => Nat.le_trans (h n) (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem radix_size (d n : Nat) : n < radix d n ∧ (n+2)^d < radix d n := by
  unfold radix
  omega

theorem slot_live (A : Loop) (d n m z u j p) : live (slot A d n m z u j p) := by
  unfold live slot Sim.zone
  dsimp
  omega

theorem entry_live (A : Loop) (d n m z q) : live (entry A d n m z q) ↔ live q := by
  unfold entry
  split
  · next l => exact iff_of_true (slot_live ..) l
  · exact Iff.rfl

theorem entry_one (A : Loop) (d n m z q) : entry A d n m z q = 1 ↔ q = 1 := by
  unfold entry
  split
  · next l => exact iff_of_false (slot_live ..).1 l.1
  · exact Iff.rfl

theorem entry_yes (A : Loop) (d n m z) : entry A d n m z 1 = 1 := by
  simp [entry,live]

theorem digit_bound {r z x y : Nat} (hz : z < r) (h : x < y) :
    r*x + z < r*y := by
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hz (r*x))
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r h)

theorem slot_lt (hm : m < radix d n) (hz : z < radix d n)
    (hu : u ≤ P.cap n) (hj : j < radix d n) (hp : p < radix d n) :
    slot A d n m z u j p < peak A d P n := by
  apply Nat.add_lt_add_left
  have g := digit_bound hm (digit_bound hz (digit_bound hj (digit_bound hp
    (Nat.lt_succ_of_le hu))))
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using g

theorem slot_bound {C : Nat → Nat} (le : m ≤ n) (sz : 2^m ≤ (n+2)^d)
    (room : peak A d P n ≤ C n) (hz : z < 2^m) (hu : u ≤ P.cap n) (hj : j ≤ m) :
    slot A d n m z u j (2^j) < C n := by
  have mn := Nat.lt_of_le_of_lt le (radix_size d n).1
  have ms := Nat.lt_of_le_of_lt sz (radix_size d n).2
  apply Nat.lt_of_lt_of_le _ room
  exact slot_lt mn (Nat.lt_trans hz ms) hu (Nat.lt_of_le_of_lt hj mn)
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj) ms)

end FirstBatch.VI.Store
