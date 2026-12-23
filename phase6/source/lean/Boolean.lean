import Explicit

/- From a concrete input-length parameter to a bound on the fraction of
   positives with at least one semantic read-once witness. -/
namespace Phase6B.Boolean
open Classical Phase6B.Shift Phase6B.Seeds Phase6B.Semantic Phase6B.Mix Phase6B.Eight
open Phase6B.Windows Phase6B.Segments Phase6B.Frequency Phase6B.Explicit
noncomputable section

theorem union_bound {m r l k : Nat} (space : m+(m*r+m*r)+k ≤ l*(r*r)) :
    (badSeeds m r l).length*2^k ≤ (seeds m (r*r) l).length := by
  let h := m+(m*r+m*r)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos h)
  calc
    _ = (badSeeds m r l).length*2^(h+k) := by rw [Nat.pow_add 2 h k]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) space)
    _ ≤ _ := grid_union m r l

theorem budget {u s m p X A D P : Nat}
    (positive : 2 ≤ u) (fit : 64*u≤m)
    (size : s ≤ 2^(4*u))
    (bad : D * 2^(64*u) ≤ A)
    (total : 2^(4*u)*P = A*2^p*2^m)
    (cnt : X ≤ D * (2^p*2) * 2^m + A * (2^p*2) * (s^7 * 2^(m-64*u+4))) :
    2^(16*u)*X ≤ P := by
  have small : s^7 * 2^(m-64*u+4) * 2^(20*u+2) ≤ 2^m := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left size 7)))
    rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have discard : D*2^(20*u+2) ≤ A :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) bad
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (4*u))
  rw [total,←Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos 1)
  have a := Nat.mul_le_mul_right (2^p*2^m) discard
  have b := Nat.mul_le_mul_left (A*2^p) small
  calc
    _ ≤ 2^(4*u+16*u)*(D*(2^p*2)*2^m + A*(2^p*2)*(s^7*2^(m-64*u+4)))*2 :=
       Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cnt)
    _ = D*2^(20*u+2)*(2^p*2^m) + (A*2^p)*(s^7*2^(m-64*u+4)*2^(20*u+2)) := by
      rw [Nat.mul_add,Nat.add_mul,show 20*u+2=4*u+16*u+2 by omega,
          Nat.pow_add 2 (4*u+16*u),Nat.pow_two]
      ac_rfl
    _ ≤ A*(2^p*2^m) + A*2^p*2^m := Nat.add_le_add a b
    _ = _ := by rw [Nat.mul_assoc A, Nat.mul_two]

def side : Nat := 2^100
def degreeN := side*side
def width (u : Nat) := Volume.block*(64*u)
def lengthN (u padding : Nat) :=
  degreeN*(4*u+degreeN*width u)+width u+1+padding
def step : Nat := degreeN*(4+degreeN*(Volume.block*64))+Volume.block*64

theorem rate_side {u : Nat} (hu : 2≤u) : side ≤ 2^(Volume.gap*(64*u)) := by
  unfold side
  exact Nat.pow_le_pow_right (by decide) (by unfold Volume.gap; omega)

theorem rate_count (u : Nat) :
    width u + (width u*side+width u*side) + 64*u ≤ 4*u*(side*side) := by
  unfold width Volume.block side
  change _ + (_*1267650600228229401496703205376 + _*1267650600228229401496703205376) + _
    ≤ _*1606938044258990275541962092341162602522202993782792835301376
  omega

abbrev Inputs (u p : Nat) := Port (width u) degreeN (4*u) p

theorem exponential {u p : Nat} {Q : Type} (hu : 2≤u)
    (G : Graph (Inputs u p) Q) (re : Reliable G target)
    (states : List Q) (pool : ∀ q, q∈states) (size : states.length ≤ 2^(4*u)) :
    2^(16*u)*(select (positives (width u) degreeN (4*u) p) (OnceData G)).length ≤
      (positives (width u) degreeN (4*u) p).length := by
  exact budget hu (m:=width u) (by unfold width Volume.block; omega) size
    (union_bound (rate_count u))
    (positive_count (d:=degreeN) (by decide) (width u) _ p)
    (finite_bound (b:=64*u) (by omega) (rate_side hu) rfl G re states pool _
      (sel_nd (positive_nd ..) _) (fun _ h => (sel_mem.mp h).2))

#print axioms rate_count
#print axioms exponential
end
end Phase6B.Boolean
