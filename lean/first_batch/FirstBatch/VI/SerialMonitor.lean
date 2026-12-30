import FirstBatch.VI.SerialSignal
import FirstBatch.VI.SerialBounds

/-! Re-simulate the writer with four bounded registers: original physical
length, index of the requested entry, accumulated answer and packed
writer configuration. An arbitrary input to this loop may ask about
any entry, including one past the end (which gives zero). -/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

namespace Reader
open DetTape

def base (d z : ℕ) := (z+2)^d

def save (r m j c p : ℕ) := r*(r*(r*m+j)+c)+p

def lenOf (r s : ℕ) := s/r/r/r
def idxOf (r s : ℕ) := s/r/r % r
def accOf (r s : ℕ) := s/r % r
def cfgOf (r s : ℕ) := s % r

variable {d z m j r p c : ℕ}

theorem unsave (hj : j < r) (hc : c < r) (hp : p < r) :
    lenOf r (save r m j c p) = m ∧ idxOf r (save r m j c p) = j ∧
    accOf r (save r m j c p) = c ∧ cfgOf r (save r m j c p) = p := by
  have pos : 0 < r := by omega
  simp only [lenOf,save,idxOf,accOf,cfgOf,Nat.mul_add_div pos,Nat.mul_add_mod,
    Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hc,Nat.div_eq_of_lt hp,
    Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hp,Nat.add_zero,and_self]

lemma save_lt (hm : m < r) (hj : j < r) (hc : c < r) (hp : p < r) :
    save r m j c p < r^4 := by
  have grow {a b k : ℕ} (ha : a < r^k) (hb : b < r) : r*a+b < r^(k+1) := by
    rw [pow_succ']
    have y := Nat.mul_le_mul_left r (show a+1 ≤ r^k from ha)
    rw [Nat.mul_succ] at y
    omega
  have h : m < r^1 := by simpa
  exact grow (grow (grow h hj) hc) hp

def update (A : Machine) (r s : ℕ) :=
  let m := lenOf r s
  let j := idxOf r s
  let p := cfgOf r s
  let v := signal A m p
  save r m (idx v j) (accOf r s + inc v j) (next A m p)

lemma update_term (A : Machine) : Binary (update A) := by
  intro a b u w
  have n := ((w.div u).div u).div u
  have j := ((w.div u).div u).mod u
  have p := w.mod u
  have c := (w.div u).mod u
  have v := signal_term A n p
  exact (u.mul ((u.mul ((u.mul n).add (idx_term v j))).add
    (c.add (inc_term v j)))).add (next_term A n p)

def monitor (A : Machine) (d : ℕ) : Loop where
  exponent := d*4
  test z s := test A (lenOf (base d z) s) (cfgOf (base d z) s)
  move z s := update A (base d z) s
  out z s := accOf (base d z) s
  test_term := fun a b =>
    let r := (a.add (Num.k 2)).pow d
    test_term A (((b.div r).div r).div r) (b.mod r)
  move_term := fun a b => update_term A ((a.add (Num.k 2)).pow d) b
  out_term := fun a b =>
    let r := (a.add (Num.k 2)).pow d
    (b.div r).mod r

variable {A : Machine} {n : ℕ} {q : A.Config (n+2)} {u : List Bool}

theorem replay (det : Deterministic A) (h : Writes A n q u)
    (hm : n+2 < base d z) (hb : A.bound (n+2) ≤ base d z)
    (hj : j < base d z) (hc : c + u.length < base d z) :
    (monitor A d).Run z
      (save (base d z) (n+2) j c (packed A (n+2) q)) (c + tally j u) := by
  have pq (q : A.Config (n+2)) : packed A (n+2) q < base d z := (packed_lt A q).trans_le hb
  have room (q : A.Config (n+2)) {j c} (hj : j < base d z) (hc : c < base d z) :
      save (base d z) (n+2) j c (packed A (n+2) q) < (monitor A d).space z := by
    change _ < (z+2)^(d*4)
    rw [pow_mul]
    exact save_lt hm hj hc (pq q)
  induction h generalizing c j with
  | @done q h =>
    have e : c < base d z := by simpa using hc
    obtain ⟨m',_,a',p'⟩ := unsave (m:=n+2) hj e (pq q)
    have l := Loop.Run.stop (room q hj e) (by
      simp only [monitor,m',p']
      exact (test_eq A q).mpr h)
    simpa only [monitor,a',tally,Nat.add_zero] using l
  | @step q q' t b a w ih =>
    have e := (Nat.le_add_right ..).trans_lt hc
    obtain ⟨m',j',a',p'⟩ := unsave (m:=n+2) hj e (pq q)
    refine .step (room q hj e) ?_ ?_
    · simp only [monitor,m',p']
      exact mt (test_eq A q).mp a.1
    · obtain ⟨i₁,i₂,eq⟩ := reading det a j t
      rw [List.length_append] at hc
      have u := ih (i₁.trans_lt hj)
        (show c + inc (signal A (n+2) (packed A (n+2) q)) j + t.length < base d z by omega)
      simp only [monitor,update,m',j',a',p',(transmit det a).1,eq,← Nat.add_assoc]
      exact u

#print axioms replay
end Reader
end FirstBatch.VI.Serial
