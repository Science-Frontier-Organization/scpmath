import Signature
import Volume

/- One specific nonempty family of parameter settings for the eight pieces. -/
namespace Phase6B.Rates
open Phase6B.Signature Phase6B.Volume Phase6B.Margin Phase6B.Frequency Phase6B.Triangle
noncomputable section

def rounds : Nat := 4722366482869108342784

def rates (b r : Nat) : Signature.Rates where
  q := 77371252455327471088173056*b
  h := 154742504910584573432168448*b
  g := gap*b
  e := 154742504910584573432168448*b
  f := gap*b
  k := bigK*b
  j := bigK*b
  r := r
  s := 2^(block*b-b)
  m := 2^(block*b-b-12*(rounds*b))
  t := rounds*b

theorem reduce_exp {a n k : Nat} (e : a*2^k ≤ 2^n) (h : k≤n) : a ≤ 2^(n-k) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos k)
  rwa [← Nat.pow_add,Nat.sub_add_cancel h]

theorem reduce_tail {n k q e b L : Nat}
    (vol : volume n k * 2^(2*b) ≤ 2^n)
    (nb : 2*b≤n) (_pos : 0<L) (slack : (2*q+e)+L < 2*(k+1))
    (bound : 2*(k+1) ≤ L*2^b) :
    TailOK n q e k (2^(n-b)) := by
  have rate : volume n k * 2^b ≤ 2^(n-b) := by
    apply reduce_exp _ (by omega)
    rw [Nat.mul_assoc,← Nat.pow_add,← Nat.two_mul]
    exact vol
  have le : 2*(k+1) * volume n k ≤ L*2^(n-b) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
    rw [Nat.mul_assoc,Nat.mul_comm (2^b)]
    exact Nat.mul_le_mul_left _ rate
  have hi := Nat.mul_lt_mul_of_pos_right slack (Nat.two_pow_pos (n-b))
  rw [Nat.add_mul] at hi
  unfold TailOK
  omega

theorem ready {b a c : Nat} (big : 100 ≤ b) (pay : 2*a+c+35184372088832*b < 2*(bigK*b+1)) :
    TailOK (block*b) a c (bigK*b) (2^(block*b-b)) := by
  apply reduce_tail (near b) (by unfold block; omega) (L:=35184372088832*b)
    (by omega) pay
  have e : (17592186044416 : Nat) ≤ 2^b :=
    Nat.pow_le_pow_right (n:=2) (i:=44) (by decide) (by omega)
  exact Nat.le_trans (by unfold bigK; omega) (Nat.mul_le_mul_left _ e)

theorem boundB {b r : Nat} (hr : r ≤ 2^(gap*b)) :
    B (rates b r) (block*b) ≤ 2^(92*(gap*b)) := by
  let g := gap*b
  have ball : volume (block*b) g ≤ 2^(44*g) := far (by unfold g block gap; omega)
  have v := Nat.mul_le_mul ball (Nat.mul_le_mul_right (2^g) hr)
  have p := Nat.pow_le_pow_left v 2
  apply Nat.le_trans p
  change (2^(44*g)*(2^g*2^g))^2 ≤ 2^(92*g)
  rw [← Nat.pow_add 2 g,←Nat.pow_add,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem threshold_aux {n g i b : Nat} (bound : b ≤ 2^(92*g))
    (gap : i + 92*g + 4 ≤ n/2048) :
    threshold n b (2^(n-i)) := by
  intro l hl h
  have e : 2^4 * (2^(l-n/2048) * 2^(n-l)*2^(92*g)) ≤ 2^(n-i) := by
    rw [←Nat.pow_add 2 (l-n/2048),←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v := reduce_exp (Volume.margin h) (by omega)
  apply Nat.lt_of_lt_of_le _ e
  have p : 0 < 2^(l-n/2048) * 2^(n-l)*2^(92*g) :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ v) bound))
    (Nat.mul_lt_mul_of_pos_right (by decide) p)

#print axioms ready
#print axioms boundB
#print axioms threshold_aux
theorem u_est {z : Signature.Rates} {n len : Nat} (h : n≤z.e+len) :
    U z n ≤ 2^len := by
  have p : 2^n ≤ 2^z.e*2^len := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  unfold U
  have h1 := Nat.div_mul_le_self (2^n) (2^z.e)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos z.e)
  rw [Nat.mul_comm (2^len)]
  exact Nat.le_trans h1 p

theorem recover {n b t : Nat} (h : b+12*t ≤ n) :
    4096^t*2^(n-b-12*t) = 2^(n-b) := by
  rw [show (4096:Nat)=2^12 from rfl,←Nat.pow_mul,←Nat.pow_add,Nat.add_sub_of_le (by omega)]

theorem gain {n b t extra w : Nat} (h : b+12*t ≤ n) (big : b+extra < t/512)
    (hu : w ≤ 2^(n+extra)) :
    512^t*w < 513^t*(4096^t*2^(n-b-12*t)) := by
  rw [recover h]
  have grow : 2^(t/512)*512^t ≤ 513^t :=
    gain_many (by decide) (by omega)
  calc
    _ ≤ 512^t * 2^(n+extra) := Nat.mul_le_mul_left _ hu
    _ < 512^t * (2^(t/512)*2^(n-b)) := by
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
      rw [←Nat.pow_add]
      exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
    _ = (2^(t/512)*512^t)*2^(n-b) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ grow

theorem valid {b r : Nat} (big : 100 ≤ b) (hr : r ≤ 2^(gap*b)) :
    Arithmetic (rates b r) (block*b) := by
  have hrb := boundB hr
  constructor
  · unfold block; omega
  · apply ready big; simp only [bigK,rates]; omega
  · apply ready big; simp only [bigK,rates,gap]; omega
  · exact hr
  · exact Nat.two_pow_pos _
  · have hh := threshold_aux (n:=block*b) (i:=b+12*(rounds*b)) hrb
       (by unfold block gap rounds; omega)
    rw [←Nat.sub_sub] at hh
    exact hh
  · rw [Nat.mul_assoc (512^_)]
    apply gain (extra:=94*(gap*b)) (n:=block*b) (b:=b) (t:=rounds*b)
        (by unfold block rounds; omega) (by unfold gap rounds; omega)
    have u := u_est (n:=block*b) (z:=rates b r) (len:=block*b/2+gap*b)
       (by simp only [rates,block,gap]; omega)
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul u u) hrb)
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem final_rate {b r : Nat} :
    8*(rates b r).s + 4096^(rates b r).t*(rates b r).m ≤ 2^(block*b-b+4) := by
  simp only [rates]
  rw [recover (by unfold block rounds;omega),Nat.pow_add]
  change 8*2^(block*b-b)+2^(block*b-b) ≤ 2^(block*b-b)*16
  omega

#print axioms valid
#print axioms final_rate

end
end Phase6B.Rates
