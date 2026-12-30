import FirstBatch.VI.Timer
import FirstBatch.VI.HaltSimple
import FirstBatch.VI.SweepLower
import FirstBatch.VI.CounterCompile

/-! # The finite pool of register files used by an untimed program -/
namespace FirstBatch.VI.Counter.Timer
open Phase7B Phase7B.Uniform Phase7B.Probe FirstBatch.VI.Sweep
open Function
variable {k K z n i j m l : ℕ} {x : Tape n} {r s u a b : R}
  {t w : List (Fin n)} {c d : Code}

structure Valid (k z : ℕ) (r : R) : Prop where
  small : ∀ i, r i < k
  empty : ∀ i, z ≤ i → r i = 0

lemma initial (h : n < k) (hz : 0 < z) : Valid k z (init n) := by
  constructor
  · intro i
    by_cases e : i=0
    · subst i
      simpa [init] using h
    · simp [init,e]
      omega
  · intro i le
    simp [init,show i ≠ 0 by omega]

lemma Valid.put (h : Valid k z r) (hi : i < z) (hm : m < k) :
    Valid k z (update r i m) := by
  constructor
  · intro j
    by_cases e : j=i
    · subst j
      simpa using hm
    rw [update_of_ne e]
    exact h.small _
  · intro j he
    rw [update_of_ne (by omega : j ≠ i)]
    exact h.empty _ he

lemma preserve (h : 1 < k) (p : Exec k x c r s t) (hz : width c < z) (v : Valid k z r) :
    Valid k z s := by
  induction p with
  | skip | stop => exact v
  | inc _ _ e => exact v.put hz e
  | dec _ i => exact v.put hz (Nat.lt_of_le_of_lt (Nat.sub_le ..) (v.small i))
  | query => exact v.put hz (Nat.lt_of_le_of_lt (Bool.toNat_le _) h)
  | seq _ _ ih jh | step _ _ _ ih jh =>
    rw [width] at hz
    apply jh
    · first | omega | rw [width]; omega
    exact ih (by omega) v
  | zero _ _ ih | pos _ _ ih | left _ ih | right _ ih =>
    rw [width] at hz
    exact ih (by omega) v

def pool (k : ℕ) : ℕ → List R
  | 0 => [fun _ => 0]
  | z+1 => (pairs (List.range k) (pool k z)).map (fun p => update p.2 z p.1)

theorem pool_length (k z : ℕ) : (pool k z).length = k^z := by
  induction z with
  | zero => simp [pool]
  | succ z ih =>
    rw [pool,List.length_map,pairs_len,List.length_range,ih,Nat.pow_succ,Nat.mul_comm]

lemma Valid.mem (h : Valid k z r) : r ∈ pool k z := by
  induction z generalizing r with
  | zero =>
    rw [pool,List.mem_singleton]
    exact funext fun i => h.empty i (Nat.zero_le _)
  | succ z ih =>
    have vz : Valid k z (update r z 0) := by
      refine ⟨(h.put (Nat.lt_succ_self _) (Nat.zero_lt_of_lt (h.small 0))).small,?_⟩
      intro i hi
      by_cases e : i=z
      · subst i; exact update_self _ _ _
      rw [update_of_ne e]
      exact h.empty _ (by omega)
    rw [pool]
    apply List.mem_map.mpr
    refine ⟨(r z,update r z 0),?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨r z,List.mem_range.mpr (h.small _),
        List.mem_map.mpr ⟨_,ih vz,rfl⟩⟩
    simp

end FirstBatch.VI.Counter.Timer
