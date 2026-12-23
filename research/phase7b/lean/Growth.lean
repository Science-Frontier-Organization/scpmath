import Flat

namespace Phase7B
open Phase6B.Boolean Phase6B.Ports Phase6B.Eight Phase6B.Segments
open Phase6B.Frequency

def Poly (f : Nat → Nat) := ∃ d : Nat, ∀ n, f n ≤ (n+2)^d

namespace Poly
variable {a b c : Nat → Nat}
theorem mono (ha : Poly a) (h : ∀ n, b n ≤ a n) : Poly b := by
  obtain ⟨d,u⟩ := ha
  exact ⟨d,fun n => Nat.le_trans (h n) (u n)⟩

theorem mul (ha : Poly a) (hb : Poly b) : Poly (fun n => a n * b n) := by
  obtain ⟨d,u⟩ := ha
  obtain ⟨e,v⟩ := hb
  exact ⟨d+e,fun n => by rw [Nat.pow_add]; exact Nat.mul_le_mul (u n) (v n)⟩

theorem add (ha : Poly a) (hb : Poly b) : Poly (fun n => a n + b n) := by
  obtain ⟨d,u⟩ := ha
  obtain ⟨e,v⟩ := hb
  refine ⟨d+e+1,fun n => ?_⟩
  have x := Nat.le_trans (u n) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d e))
  have y := Nat.le_trans (v n) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left e d))
  rw [Nat.pow_succ,Nat.mul_add,Nat.mul_two]
  exact Nat.le_trans (Nat.add_le_add x y) (Nat.le_add_left ..)

theorem konst (c : Nat) : Poly (fun _ => c) :=
  ⟨c,fun n => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega) _)⟩

theorem size : Poly (fun n => n) := ⟨1,by intro n; simp⟩

theorem pow (k : Nat) : Poly (fun n => (n+2)^k) := ⟨k,fun _ => Nat.le_refl _⟩
end Poly

def cutoff (d : Nat) :=
  let K := (2*d)*step
  den + (K+1)*(K+1)

theorem below (d n : Nat) (h : cutoff d ≤ n) : (n+2)^d ≤ 2^(n/step) := by
  let K := (2*d)*step
  let b := n/(K+1)
  have a : K+1 ≤ b := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mpr
    exact Nat.le_trans (Nat.le_add_left _ den) h
  have y : n < (b+1)*(K+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mp (Nat.lt_succ_self _)
  have z : n+2 ≤ (b+1)*(K+2) := by
    rw [show K+2=K+1+1 from rfl,Nat.mul_succ]
    omega
  have h1 : b+1 ≤ 2^b := Nat.lt_two_pow_self
  have h2 : K+2 ≤ 2^b := by omega
  have le : n+2 ≤ 2^(b+b) := by
    rw [Nat.pow_add]
    exact Nat.le_trans z (Nat.mul_le_mul h1 h2)
  have small : (b+b)*d ≤ n/step := by
    apply (Nat.le_div_iff_mul_le step_pos).mpr
    calc
      _ = b*K := by unfold K; rw [←Nat.two_mul b]; ac_rfl
      _ ≤ b*(K+1) := Nat.mul_le_mul_left _ (Nat.le_succ K)
      _ ≤ n := Nat.div_mul_le_self _ _
  apply Nat.le_trans (Nat.pow_le_pow_left le d)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) small

theorem eventual (f : Nat → Nat) (h : Poly f) :
    ∃ N, den≤N ∧ ∀ n, N≤n → f n + quota n ≤ 2^(n/step) := by
  have q : Poly quota := Poly.size.mono (fun n => Nat.div_le_self n den)
  obtain ⟨d,hb⟩ := h.add q
  exact ⟨cutoff d,Nat.le_add_right ..,fun n hn => Nat.le_trans (hb n) (below d n hn)⟩

def SmallWitness (f : Language) (k : Nat → Nat) : Prop :=
  ∃ bound : Nat → Nat, Poly bound ∧
    ∀ n, ∃ (Q : Type) (G : Graph (Fin n) Q) (qs : List Q),
      (∀ q, q∈qs) ∧ qs.length ≤ bound n ∧ Reliable G (f n) ∧
      ∀ x, f n x → Cheap G (k n) x

theorem nonuniform_lower (budget : Nat → Nat)
    (small : ∃ N, ∀ n, N ≤ n → budget n ≤ quota n) :
    ¬ SmallWitness hard budget := by
  rintro ⟨f,p,a⟩
  obtain ⟨u,b,h⟩ := eventual f p
  obtain ⟨v,g⟩ := small
  let n := u+v
  obtain ⟨Q,G,qs,pool,size,ok,cc⟩ := a n
  have big : den≤n := by unfold n; omega
  have full : ∀ x, hard n x → Cheap G (quota n) x := by
    intro x hx
    obtain ⟨t,r,c⟩ := cc x hx
    exact ⟨t,r,Nat.le_trans c (g n (by unfold n; omega))⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_right size _)
    (h n (by unfold n; omega))) (binary_lower big G ok qs pool full)

#print axioms eventual
#print axioms nonuniform_lower
end Phase7B
