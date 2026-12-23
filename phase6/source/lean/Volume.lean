import Triangle

/- Integer Chernoff estimates for all three binomial volumes of the eight cuts.
   All large powers are handled symbolically. -/
namespace Phase6B.Volume
open Phase6B.Triangle Phase6B.Semantic
noncomputable section

theorem accum (n k : Nat) : volume n (k+1) = volume n k + choose n (k+1) := by
  unfold volume
  rw [List.range_succ,List.map_append]
  generalize List.map (choose n) (List.range (k + 1)) = L
  induction L with
  | nil => simp
  | cons a l ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

theorem vol_zero (n : Nat) : volume n 0 = 1 := by
  simp [volume,List.range_succ,choose]

theorem pascal (n k : Nat) :
    volume (n+1) (k+1) = volume n k + volume n (k+1) := by
  induction k with
  | zero => simp [accum,vol_zero,choose,Nat.add_assoc]
  | succ k ih =>
    rw [accum (n+1),ih,accum n (k+1),accum n k,choose]
    omega

theorem weighted (n k a b : Nat) (le : a≤b) :
    volume n k * a^k * b^n ≤ (a+b)^n * b^k := by
  induction n generalizing k with
  | zero =>
    have e : volume 0 k = 1 := by
      induction k with
      | zero => exact vol_zero _
      | succ k ih => rw [accum,ih,choose]
    simpa [e] using Nat.pow_le_pow_left le k
  | succ n ih =>
    cases k with
    | zero =>
      simp only [vol_zero,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
      exact Nat.pow_le_pow_left (Nat.le_add_left b a) _
    | succ k =>
      calc
        _ = volume n k * a^k * b^n * (a*b) +
            volume n (k+1) * a^(k+1) * b^n * b := by
              rw [pascal,Nat.add_mul,Nat.add_mul,Nat.pow_succ a,Nat.pow_succ b n]
              ac_rfl
        _ ≤ (a+b)^n * b^k * (a*b) + (a+b)^n * b^(k+1) * b :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (ih k)) (Nat.mul_le_mul_right _ (ih _))
        _ = _ := by rw [Nat.pow_succ (a+b),Nat.mul_add,Nat.add_mul,Nat.pow_succ b]; ac_rfl

theorem increase (k p : Nat) : p^k * (p+k) ≤ (p+1)^k * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (p^k * (p+k))*p+p^k*p := by
        rw [Nat.pow_succ p,← Nat.add_assoc,Nat.mul_add _ _ 1,Nat.mul_one]; ac_rfl
      _ ≤ (p+1)^k*p*p+(p+1)^k*p :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ p) k))
      _ = _ := by rw [Nat.pow_succ,Nat.mul_succ,Nat.add_mul]

theorem decrease (k p : Nat) :
    (p+1)^k * (p+1) ≤ p^k * (p+1) + k * (p+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ((p+1)^k * (p+1)) * (p+1) := by rw [Nat.pow_succ]
      _ ≤ (p^k * (p+1) + k * (p+1)^k) * (p+1) := Nat.mul_le_mul_right _ ih
      _ = p^(k+1)*(p+1) + (k*(p+1)^(k+1) + p^k*(p+1)) := by
        rw [Nat.add_mul,Nat.mul_succ (p^k*(p+1)) p,Nat.pow_succ p,
            Nat.pow_succ (p+1),← Nat.mul_assoc k]; ac_rfl
      _ ≤ _ := by
        rw [Nat.succ_mul]
        apply Nat.add_le_add_left
        apply Nat.add_le_add_left
        rw [Nat.pow_succ (p+1)]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ p) k)

theorem ratio_down {i j x y a b : Nat} (h : i≤j) (le : y≤x) (pos : 0<y)
    (e : x^j*a ≤ y^j*b) : x^i*a ≤ y^i*b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,Nat.pow_add] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) pos)
  calc
    _ = x^i*y^k*a := by ac_rfl
    _ ≤ x^i*x^k*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left le k))
    _ ≤ y^i*y^k*b := e
    _ = _ := by ac_rfl

theorem ratio_up {a b p q t : Nat} (e : a^p * b ≤ q^p * t) (k : Nat) :
    a^(p*k)*b^k ≤ q^(p*k)*t^k := by
  rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow,←Nat.mul_pow]
  exact Nat.pow_le_pow_left e _

theorem gain_two {p : Nat} (hp : 0<p) :
    2*p^p ≤ (p+1)^p := by
  apply Nat.le_of_mul_le_mul_right _ hp
  have e := increase p p
  rw [← Nat.two_mul] at e
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) e

theorem gain_many {p s j : Nat} (hp : 0<p) (e : p*s≤j) :
    2^s*p^j ≤ (p+1)^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (gain_two hp) _)
    (Nat.pow_le_pow_left (Nat.le_succ _) _)

#print axioms weighted
#print axioms gain_many
theorem small_block {q i z a b : Nat} (sum : z+i=q+1)
    (cost : (q+1)*a ≤ z*b) :
    (q+1)^i*a ≤ q^i*b := by
  have estimate : (q+1)^i*z ≤ q^i*(q+1) := by
    have de := decrease i q
    apply Nat.le_of_add_le_add_right (b:= (q+1)^i*i)
    rw [← Nat.mul_add,sum,Nat.mul_comm ((q+1)^i) i]
    exact de
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
  calc
    _ = (q+1)^i*((q+1)*a) := by ac_rfl
    _ ≤ (q+1)^i*(z*b) := Nat.mul_le_mul_left _ cost
    _ = (q+1)^i*z*b := (Nat.mul_assoc ..).symm
    _ ≤ q^i*(q+1)*b := Nat.mul_le_mul_right _ estimate
    _ = _ := by ac_rfl

theorem weighted_end {a b c k j s : Nat} (ab : a ≤ b) (sum : a+b=2*c)
    (hb : 0<b) (hc : 0<c)
    (boost : 2^s*c^(2*k+j) ≤ a^k*b^(k+j)) :
    volume (2*k+j) k * 2^s ≤ 2^(2*k+j) := by
  let n := 2*k+j
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.pow_pos (n:=n) hc) (Nat.pow_pos (n:=k) hb))
  calc
    _ = volume n k * (2^s*c^n)*b^k := by unfold n; ac_rfl
    _ ≤ volume n k * (a^k*b^(k+j))*b^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ boost)
    _ = volume n k * a^k * b^n := by
       have e : n = k+j+k := by unfold n; omega
       rw [← Nat.mul_assoc (volume n k),Nat.mul_assoc (volume n k*a^k),← Nat.pow_add,←e]
    _ ≤ (a+b)^n*b^k := weighted _ _ _ _ ab
    _ = _ := by rw [sum,Nat.mul_pow]; unfold n; ac_rfl

theorem bias {a b c i p k j s n : Nat} (ab : a ≤ b) (sum : a+b=2*c)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : 0<p)
    (c2 : c*c=a*b+1) (z : Nat) (de : z+i=a*b+1)
    (price : (a*b+1)*(c*(p+1)) ≤ z*(b*p))
    (nk : n=2*k+j) (sz : k≤i*j) (jump : p*s≤j) :
    volume n k * 2^s ≤ 2^n := by
  subst n
  apply weighted_end ab sum hb hc
  have base := small_block de price
  have e := ratio_down sz (Nat.le_succ _) (Nat.mul_pos ha hb) (ratio_up base j)
  rw [Nat.succ_eq_add_one,← c2,Nat.mul_pow c c,Nat.mul_pow c (p+1),Nat.mul_pow a b,
    Nat.mul_pow b p] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=j) hp)
  calc
    _ = c^k*c^k*(c^j*(2^s*p^j)) := by
      rw [Nat.two_mul,Nat.pow_add,Nat.pow_add]
      ac_rfl
    _ ≤ c^k*c^k*(c^j*(p+1)^j) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (gain_many hp jump))
    _ ≤ a^k*b^k*(b^j*p^j) := e
    _ = _ := by rw [Nat.pow_add]; ac_rfl

#print axioms bias

def block : Nat := 309485009821309884352692224
def bigK : Nat := 154742504910637349990301696
def gap : Nat := 70368744177664

theorem near (b : Nat) : volume (block*b) (bigK*b)*2^(2*b) ≤ 2^(block*b) := by
  unfold block bigK
  apply bias (a:=8796093022207) (c:=8796093022208) (b:=8796093022209)
    (i:=4398046511103) (p:=17592186044416) (j:=35184372088832*b)
    (z:=8796093022208*8796093022208-4398046511103) <;> first | decide | omega

theorem margin {l n : Nat} (big : n≤3*l) :
    volume l (11*l/24)*2^(n/2048) ≤ 2^l := by
  apply bias (a:=13) (c:=14) (b:=15) (i:=6) (p:=28) (j:=l-2*(11*l/24))
     (z:=190) <;> first | decide | omega

theorem sparse {p u k g n : Nat} (power : p=2^k) (even : p=2*u) (pos : 0<p)
    (h : n ≤ u*(2*g)) : volume n g ≤ 2^((2+k)*g) := by
  have base : (p+1)^u*1 ≤ p^u*2 :=
    small_block (z:=u+1) (by omega) (by omega)
  have up := ratio_up base (2*g)
  rw [Nat.one_pow,Nat.mul_one] at up
  have grow : (p+1)^n*1 ≤ p^n*2^(2*g) :=
    ratio_down h (Nat.le_succ _) pos (by rw [Nat.mul_one]; exact up)
  rw [Nat.mul_one] at grow
  have w := weighted n g 1 p pos
  rw [Nat.one_pow,Nat.mul_one,Nat.add_comm 1] at w
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=n) pos)
  calc
    _ ≤ _ := w
    _ ≤ p^n*2^(2*g)*p^g := Nat.mul_le_mul_right _ grow
    _ = _ := by
      rw [power,← Nat.pow_mul 2 k g,Nat.add_mul,Nat.pow_add]
      ac_rfl

theorem far {g n : Nat} (h : n ≤ 4398046511104*g) :
    volume n g ≤ 2^(44*g) := by
  exact sparse (p:=4398046511104) (u:=2199023255552) (k:=42) rfl rfl (by decide)
    (by omega)

#print axioms near
#print axioms margin
#print axioms far

end
end Phase6B.Volume
