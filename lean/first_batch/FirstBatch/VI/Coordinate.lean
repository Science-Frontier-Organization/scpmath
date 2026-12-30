import FirstBatch.I.FlatInput
import FirstBatch.VI.Keys
import FirstBatch.VI.SweepLength
import FirstBatch.VI.FootprintSpace

/-! # VI, Theorem 6.1 — logspace coordinate bijection with paper I

Both papers use the same numbered binary word. We implement the typed
port-to-address bijection and its inverse on a single binary query
consisting of the input length paired with one coordinate. The space
estimate below is in terms of the original input length. -/

namespace FirstBatch.VI.Coordinate
open Phase6B Phase6B.Boolean Phase6B.Explicit Phase6B.Frequency
open Phase7B Phase7B.TapeMachine
open Sweep
noncomputable section

variable {m d l p u n : ℕ}

/-- Binary query codes. The four tags distinguish the parity bit, a data
bit, a padding bit, and a coefficient indexed by row and column. -/
def code : Port m d l p → ℕ
  | .seal => Keys.pair 0 0
  | .source i => Keys.pair 1 i.val
  | .tail i => Keys.pair 2 i.val
  | .coeff j k => Keys.pair 3 (Keys.pair j.val k.val)

/-- Here r is a row width. The answer is the printed zero-based address. -/
def locate (m p r c : ℕ) :=
  if Keys.fst c < 1 then 0
  else if Keys.fst c < 2 then 1 + Keys.snd c
  else if Keys.fst c < 3 then 1 + m + Keys.snd c
  else 1 + m + p + (r * Keys.fst (Keys.snd c) + Keys.snd (Keys.snd c))

/-- Invert the address using two cut points and Euclidean division. -/
def unpack (m p r i : ℕ) :=
  if i < 1 then Keys.pair 0 0
  else if i < 1+m then Keys.pair 1 (i-1)
  else if i < 1+m+p then Keys.pair 2 (i-(1+m))
  else Keys.pair 3 (Keys.pair ((i-(1+m+p))/r) ((i-(1+m+p))%r))

theorem locate_code (a : Port m d l p) : locate m p (l+d*m) (code a) = addr a := by
  cases a <;> simp [locate,code,addr]

theorem code_injective : Function.Injective (code (m:=m) (d:=d) (l:=l) (p:=p)) := by
  intro a b h
  apply location_inj
  rw [← locate_code a,← locate_code b,h]

theorem unpack_addr (a : Port m d l p) : unpack m p (l+d*m) (addr a) = code a := by
  cases a with
  | «seal» => rw [addr,unpack,if_pos (by decide),code]
  | source i =>
    rw [addr,unpack,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,code]
  | tail i =>
    rw [addr,unpack,if_neg (by omega),if_neg (by omega),if_pos (by omega),
      Nat.add_sub_cancel_left,code]
  | coeff j k =>
    have hr : 0 < l + d*m := Nat.zero_le k.val |>.trans_lt k.isLt
    rw [addr,unpack,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      Nat.add_sub_cancel_left,Nat.mul_add_div hr,Nat.div_eq_of_lt k.isLt,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt,code]

def row (n : ℕ) := 4*units n + degreeN * width (units n)

def forward (q : ℕ) :=
  locate (width (units (Keys.fst q))) (extra (Keys.fst q)) (row (Keys.fst q)) (Keys.snd q)

def inverse (q : ℕ) :=
  unpack (width (units (Keys.fst q))) (extra (Keys.fst q)) (row (Keys.fst q)) (Keys.snd q)

theorem forward_eq (hp : p < step) (e : lengthN u p = n) (a : Inputs u p) :
    forward (Keys.pair n (code a)) = (number e a).val := by
  obtain ⟨hu,hp'⟩ := quotient hp e
  simp only [forward,Keys.fst_pair,Keys.snd_pair,row,hu,hp']
  exact locate_code a

theorem inverse_eq (hp : p < step) (e : lengthN u p = n) (i : Fin n) :
    inverse (Keys.pair n i.val) = code (Phase7B.decode e i) := by
  obtain ⟨hu,hp'⟩ := quotient hp e
  simp only [inverse,Keys.fst_pair,Keys.snd_pair,row,hu,hp']
  have a : addr (Phase7B.decode e i) = i.val := congrArg Fin.val (code_back e i)
  rw [← a]
  exact unpack_addr _

/-- The arithmetic inverse computes exactly the coordinate selected in
the archived flattening theorem. The equivalence includes uniqueness. -/
theorem inverse_iff (hp : p < step) (e : lengthN u p = n) (i : Fin n) (a : Inputs u p) :
    inverse (Keys.pair n i.val) = code a ↔ number e a = i := by
  rw [inverse_eq hp e,code_injective.eq_iff]
  exact ⟨fun h => h ▸ code_back e i,fun h => num_inj e _ _ ((code_back e i).trans h.symm)⟩

private theorem division {F G : ℕ → ℕ} (f : LogMap F) (g : LogMap G) :
    LogMap (fun z => F z / G z) := f.combine (W:=Nat.div) g (fun u v => u.div v)

private theorem residue {F G : ℕ → ℕ} (f : LogMap F) (g : LogMap G) :
    LogMap (fun z => F z % G z) := f.combine (W:=Nat.mod) g (fun u v => u.mod v)

private theorem parameters :
    LogMap (fun z => width (units (Keys.fst z))) ∧
    LogMap (fun z => extra (Keys.fst z)) ∧ LogMap (fun z => row (Keys.fst z)) := by
  have v := Keys.first.sub (LogMap.const 1)
  have hu := division v (LogMap.const step)
  have hm := (LogMap.const Volume.block).mul ((LogMap.const 64).mul hu)
  exact ⟨hm,residue v (LogMap.const step),
    ((LogMap.const 4).mul hu).add ((LogMap.const degreeN).mul hm)⟩

theorem forward_log : LogMap forward := by
  obtain ⟨hm,hp,hr⟩ := parameters
  have ht := Keys.first.comp Keys.second
  have ha := Keys.second.comp Keys.second
  have b := (LogMap.const 1).add hm
  exact ht.select (LogMap.const 1) (LogMap.const 0)
    (ht.select (LogMap.const 2) ((LogMap.const 1).add ha)
      (ht.select (LogMap.const 3) (b.add ha)
        ((b.add hp).add ((hr.mul (Keys.first.comp ha)).add (Keys.second.comp ha)))))

theorem inverse_log : LogMap inverse := by
  obtain ⟨hm,hp,hr⟩ := parameters
  have b := (LogMap.const 1).add hm
  have c := b.add hp
  have a := Keys.second.sub c
  exact Keys.second.select (LogMap.const 1) (LogMap.const (Keys.pair 0 0))
    (Keys.second.select b (Keys.encode (LogMap.const 1) (Keys.second.sub (LogMap.const 1)))
      (Keys.second.select c (Keys.encode (LogMap.const 2) (Keys.second.sub b))
        (Keys.encode (LogMap.const 3) (Keys.encode (division a hr) (residue a hr)))))

theorem fixed_tables : TapeMap forward ∧ TapeMap inverse :=
  ⟨length_iff.mp forward_log,length_iff.mp inverse_log⟩

/-- One fixed polynomial bound for a binary pairing, allowing for the two
extra units in the bit estimate for the length register. -/
private lemma pair_le {i j b : ℕ} (hb : 2 ≤ b) (hi : i ≤ b) (hj : j ≤ b) :
    Keys.pair i j + 2 ≤ b^5 := by
  calc
    _ ≤ (b+b)^2+b+2 := Nat.add_le_add_right
      (Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add hi hj) 2) hi) _
    _ ≤ 8*b^2 := by nlinarith
    _ ≤ b^3*b^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 3)
    _ = _ := (pow_add b 3 2).symm

private lemma raise (n k : ℕ) (h : 0 < k) : n+2 ≤ (n+2)^k := by
  simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < n+2 by omega) h

lemma code_bound (a : Port m d l p) (h : addr a < n) : code a ≤ (n+2)^25 := by
  have h5 := raise n 5 (by decide)
  have tag (t x : ℕ) (ht : t ≤ 3) (hx : x ≤ (n+2)^5) :
      Keys.pair t x ≤ (n+2)^25 := by
    have ht' : t ≤ (n+2)^5 := le_trans (by omega : t ≤ n+2) h5
    have b := pair_le (by omega : 2 ≤ (n+2)^5) ht' hx
    rw [← pow_mul] at b
    exact le_trans (Nat.le_add_right _ 2) b
  cases a with
  | «seal» => exact tag 0 0 (by decide) (Nat.zero_le _)
  | source i =>
    rw [addr] at h
    exact tag 1 i.val (by decide) (le_trans (by omega : i.val ≤ n+2) h5)
  | tail i =>
    rw [addr] at h
    exact tag 2 i.val (by decide) (le_trans (by omega : i.val ≤ n+2) h5)
  | coeff j k =>
    rw [addr] at h
    have r : j.val ≤ (l+d*m)*j.val := Nat.le_mul_of_pos_left _ (by omega)
    exact tag 3 _ (by decide) <| le_trans (Nat.le_add_right _ 2)
      (pair_le (by omega : 2 ≤ n+2) (by omega : j.val ≤ n+2) (by omega : k.val ≤ n+2))

theorem query_bound {i : ℕ} (hi : i ≤ (n+2)^25) :
    Keys.pair n i + 2 ≤ (n+2)^125 := by
  have h := raise n 25 (by decide)
  have b := pair_le (by omega : 2 ≤ (n+2)^25) (by omega : n ≤ (n+2)^25) hi
  rw [← pow_mul] at b
  exact b

private lemma log_bound {q t : ℕ} (h : q+2 ≤ (n+2)^t) :
    Real.logb 2 ((q:ℝ)+2) ≤ (t:ℝ)*Real.logb 2 ((n:ℝ)+2) := by
  have b : (q:ℝ)+2 ≤ ((n:ℝ)+2)^t := by exact_mod_cast h
  have hz : (0:ℝ) < (q:ℝ)+2 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_two
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hz b
  rwa [Real.logb_pow] at e

/-- Include the finite control, head position and both writable tracks.
The factor is independent of n and of the queried coordinate. -/
theorem query_bits (A : Machine) {i : ℕ} (hi : i ≤ (n+2)^25) :
    (Footprint.bits A (Keys.pair n i):ℝ) ≤
      ((Footprint.coefficient A * 125:ℕ):ℝ) * Real.logb 2 ((n:ℝ)+2) := by
  have t := log_bound (query_bound hi)
  rw [Nat.cast_mul,mul_assoc]
  exact (Footprint.bits_bound A _).trans
    (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _))

def Answer (A : Machine) (n i y : ℕ) : Prop :=
  Outputs A (Keys.pair n i) (A.start (Keys.pair n i)) y ∧
    (Footprint.bits A (Keys.pair n i):ℝ) ≤
      ((Footprint.coefficient A * 125:ℕ):ℝ) * Real.logb 2 ((n:ℝ)+2)

/-- The same two fixed tables work for all lengths. Every valid typed
coordinate is sent to its physical address and every physical address
is sent back to its unique typed coordinate. Below B the language is empty. -/
theorem provenance :
    (∀ n, n < den → ∀ x, ¬ hard n x) ∧
    ∃ A B : Machine, Deterministic A ∧ QueryFree A ∧ Deterministic B ∧ QueryFree B ∧
      ∀ n, den ≤ n → ∃ e : lengthN (units n) (extra n) = n,
        let φ := FirstBatch.I.Flat.positions e
        (∀ x, hard n x ↔ FirstBatch.I.f n x) ∧
        (∀ w, hard n (FirstBatch.I.Flat.binary e w) ↔ target w) ∧
        (∀ a, Answer A n (code a) (φ a).val) ∧
        (∀ i : Fin n, Answer B n i.val (code (φ.symm i))) ∧
        ∀ i : Fin n, ∀ a : Inputs (units n) (extra n),
          Outputs B (Keys.pair n i.val) (B.start (Keys.pair n i.val)) (code a) ↔ φ a = i := by
  obtain ⟨⟨A,da,qa,ha⟩,⟨B,db,qb,hb⟩⟩ := fixed_tables
  refine ⟨fun _ h _ w => (not_le.mpr h) w.1,A,B,da,qa,db,qb,?_⟩
  intro n hn
  have h : 2*step+1 ≤ n := by unfold den at hn; have := Phase6B.Ports.step_pos; omega
  obtain ⟨_,hp,e⟩ := FirstBatch.I.exact_layout h
  refine ⟨e,FirstBatch.I.coincide hn,hard_iff hn hp e,?_,?_,?_⟩
  · intro a
    have z := ha (Keys.pair n (code a))
    rw [forward_eq hp e] at z
    exact ⟨z,query_bits A (code_bound a (number e a).isLt)⟩
  · intro i
    have z := hb (Keys.pair n i.val)
    rw [inverse_eq hp e] at z
    exact ⟨z,query_bits B ((le_trans (by omega : i.val ≤ n+2) (raise n 25 (by decide))))⟩
  · intro i a
    have z := hb (Keys.pair n i.val)
    constructor
    · intro y
      exact (inverse_iff hp e i a).mp (Outputs.unique db z y)
    · intro y
      rwa [← (inverse_iff hp e i a).mpr y]

#print axioms inverse_iff
#print axioms fixed_tables
#print axioms query_bits
#print axioms provenance

end
end FirstBatch.VI.Coordinate
