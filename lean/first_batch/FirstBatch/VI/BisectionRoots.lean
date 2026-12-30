import FirstBatch.VI.Bisection
import FirstBatch.VI.SweepLength

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

namespace Bisection

def digits (n : ℕ) := (n+2).log2+1

theorem fits (n p : ℕ) (h : 0 < p) :
    n^p < 2^(digits n*p) ∧ top p n < 2^(digits n*p) := by
  have e : n+2 < 2^(digits n) := (Nat.log2_lt (by omega : n+2 ≠ 0)).mp (Nat.lt_succ_self _)
  rw [pow_mul,top]
  exact ⟨Nat.pow_lt_pow_left (by omega) h.ne',Nat.pow_lt_pow_left (by omega) h.ne'⟩

theorem start {n d m : ℕ} {test : ℕ → ℕ → ℕ} (t : Binary test) (hd : 0 < d)
    (cap : m ≤ top d n) (ok : ∀ s, test n s = 0 ↔ m ≤ s) :
    Within (search d t) n (digits n*d) 0 m := by
  have r := succeeds t ok (Nat.zero_le _) cap le_rfl (digits n*d)
    (by simpa only [Nat.sub_zero] using (fits n d hd).2)
  simpa only [store,Nat.mul_zero,Nat.sub_self] using r

def lowerTest (p q n s : ℕ) := if n^p < (s+1)^q then 0 else 1
def upperTest (p q n s : ℕ) := if s^q < n^p then 1 else 0

theorem lowerNum (p q : ℕ) : Binary (lowerTest p q) :=
  fun a b => ((a.pow p).lt ((b.add (Num.k 1)).pow q)).pick (Num.k 0) (Num.k 1)

theorem upperNum (p q : ℕ) : Binary (upperTest p q) :=
  fun a b => ((b.pow q).lt (a.pow p)).pick (Num.k 1) (Num.k 0)

/-- The literal two bounded binary searches from Appendix C. -/
theorem binary {p q : ℕ} (hp : 0<p) (hq : 0<q) (n : ℕ) :
    let d := ⌈(p:ℝ)/q⌉₊
    Within (search d (lowerNum p q)) n (digits n*d) 0 (lowerRoot p q n) ∧
    Within (search d (upperNum p q)) n (digits n*d) 0 (upperRoot p q n) := by
  intro d
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have cap := root_cap p hq n
  constructor
  · apply start _ hd (cap.1.trans cap.2)
    intro s
    simp [lowerTest,← lower_test hq]
  · apply start _ hd cap.2
    intro s
    simp [upperTest,← upper_test hq]

theorem lemmaC1_tape {p q : ℕ} (hp : 0<p) (hq : 0<q) :
    Sweep.TapeMap (lowerRoot p q) ∧ Sweep.TapeMap (upperRoot p q) :=
  ⟨Sweep.length_iff.mp ⟨_,fun n => (binary hp hq n).1.run⟩,
    Sweep.length_iff.mp ⟨_,fun n => (binary hp hq n).2.run⟩⟩

#print axioms binary
#print axioms lemmaC1_tape
end Bisection
end
end FirstBatch.VI
