import FirstBatch.I.Gates
import FirstBatch.I.Upper

/-! A direct connection algorithm for the trees in Proposition 4.
The fixed terms read the length n, depth k and address p. They never
evaluate a subcircuit on an input tape. -/
namespace FirstBatch.Circuits
open Phase7B Phase7B.Uniform Phase7B.Probe


theorem inspect_const (b q n k p) :
    inspect (.const b) q n k p = if k = 0 then label (.const b) q else 0 := by
  cases k <;> simp [inspect,digits,follow,nextGate]

theorem inspect_input (i q n k p) :
    inspect (.input i) q n k p = if k = 0 then label (.input i) q else 0 := by
  cases k <;> simp [inspect,digits,follow,nextGate]

theorem inspect_pair (op a c q n k p) :
    inspect (.pair op a c) q n k p =
      if k = 0 then label (.pair op a c) q
      else if p % (n+2) < 2 then
        if p % (n+2) = 0 then inspect a q n (k-1) (p/(n+2))
        else inspect c q n (k-1) (p/(n+2))
      else 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [inspect,digits,follow,nextGate,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    by_cases u : p % (n+2) < 2 <;> by_cases v : p % (n+2) = 0 <;> simp [u,v]

theorem inspect_fan (b r f q n k p) :
    inspect (.fan b r f) q n k p =
      if k = 0 then label (.fan b r f) q
      else if p % (n+2) < r then inspect (f (p%(n+2))) q n (k-1) (p/(n+2))
      else 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [inspect,digits,follow,nextGate,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    by_cases u : p % (n+2) < r <;> simp [u]

theorem inspect_if {h : Prop} [Decidable h] (t u q n k p) :
    inspect (if h then t else u) q n k p =
      if h then inspect t q n k p else inspect u q n k p := by split <;> rfl

variable {n m k p i : Env → Nat} {f : Env → Env}

theorem constant_num {b : Env → Bool} (hb : Bit b) (q : Field) (u : Num k) :
    Num (fun e => if k e = 0 then label (.const (b e)) q else 0) := by
  apply (u.eq (Num.k 0)).pick _ (Num.k 0)
  cases q <;> simp only [label]
  · exact Num.k _
  · exact Num.k _
  · exact Num.k _
  · exact hb.toNat

theorem inspect_num (a : Formula) (q : Field)
    (N : Num n) (M : Num m) (K : Num k) (P : Num p) (F : Well f) :
    Num (fun e => inspect (emit (m e) (f e) a) q (n e) (k e) (p e)) := by
  induction a generalizing k p f with
  | literal b =>
    simp only [emit,inspect_const]
    exact constant_num (Bit.k b) _ K
  | lt x y =>
    simp only [emit,inspect_const]
    exact constant_num (((F.eval x).lt (F.eval y)).dec) _ K
  | read j =>
    simp only [emit,inspect_if,inspect_const,inspect_input]
    apply ((F.eval j).lt M).pick _ (constant_num (Bit.k false) q K)
    apply (K.eq (Num.k 0)).pick _ (Num.k 0)
    cases q <;> simp only [label]
    · exact Num.k _
    · exact Num.k _
    · exact F.eval j
    · exact Num.k _
  | both op x y ix iy =>
    simp only [emit,inspect_pair]
    have B := N.add (Num.k 2)
    have I := P.mod B
    have U := P.div B
    have L := K.sub (Num.k 1)
    apply (K.eq (Num.k 0)).pick _ (((I.lt (Num.k 2))).pick
      ((I.eq (Num.k 0)).pick (ix L U F) (iy L U F)) (Num.k 0))
    cases q <;> simp only [label] <;> exact Num.k _
  | fold op z t a ih =>
    simp only [emit,inspect_fan]
    have R := M.min (F.eval t)
    have B := N.add (Num.k 2)
    have I := P.mod B
    apply (K.eq (Num.k 0)).pick _ ((I.lt R).pick
      (ih (K.sub (Num.k 1)) (P.div B) (F.push I)) (Num.k 0))
    cases q <;> simp only [label]
    · exact Num.k _
    · exact R
    · exact Num.k _
    · exact Num.k _

/-- A bounded power uses a fixed term even when the queried depth is a register. -/
def pitch : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | d+1, n, k => if k = d+1 then (n+2)^(d+1) else pitch d n k

theorem pitch_eq {d n k : Nat} (le : k ≤ d) : pitch d n k = (n+2)^k := by
  induction d with
  | zero => rw [show k=0 by omega]; rfl
  | succ d ih =>
    rw [pitch]; split
    · congr 1; omega
    · exact ih (by omega)

theorem pitch_num (d : Nat) (N : Num n) (K : Num k) :
    Num (fun e => pitch d (n e) (k e)) := by
  induction d with
  | zero => exact Num.k 1
  | succ d ih =>
    simp only [pitch]
    exact (K.eq (Num.k (d+1))).pick ((N.add (Num.k 2)).pow _) ih

def Direct (C : Nat → Tree) (d : Nat) : Prop :=
  (∀ q : Field, Num (fun e => inspect (C e.length) q e.length e.choice e.here)) ∧
  Pred (fun e => e.choice ≤ d ∧ e.here < pitch d e.length e.choice) ∧
  Num (fun e => e.here + pitch d e.length e.choice * e.idx 0)

theorem direct_terms (a : Formula) {M : Env → Nat} (m : Num M) (d : Nat) :
    (∀ q : Field, Num (fun e => inspect (emit (M e) (Program.initialEnv (M e)) a)
        q e.length e.choice e.here)) ∧
    Pred (fun e => e.choice ≤ d ∧ e.here < pitch d e.length e.choice) ∧
    Num (fun e => e.here + pitch d e.length e.choice * e.idx 0) := by
  refine ⟨fun q => inspect_num _ q len m guess state (Well.regs m (Num.k 0) (Num.k 0)),?_,?_⟩
  · simpa only [Nat.not_lt] using
      (((Num.k d).lt guess).neg.meet (state.lt (pitch_num d len guess)))
  · exact state.add ((pitch_num d len guess).mul (normal.2.2.2 0))

def Generated (f : Language) :=
  ∃ (d : Nat) (C : Nat → Tree), Direct C d ∧ (∀ n, (C n).within d n) ∧
    Poly (fun n => (n+2)^d) ∧ Poly (fun n => (C n).gates) ∧
    (∀ n x, (C n).eval x = true ↔ f n x)

theorem generated {f} (h : UniformAC f) : Generated f := by
  obtain ⟨a,K,pa,Kt,le,ok⟩ := h
  let C := fun n => emit (K n) (Program.initialEnv (K n)) a
  have sh (n) : (C n).within (depth a) n := emit_within a (le n) _ (Nat.le_refl _)
  refine ⟨depth a,C,direct_terms a Kt _,sh,Poly.pow _,?_,?_⟩
  · refine ⟨2 * depth a,fun n => Nat.le_trans (Tree.polynomial _ (sh n)) ?_⟩
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    rw [Nat.pow_two,Nat.mul_add]
    omega
  · intro n x
    unfold C
    rw [emit_eval pa]
    exact ok n x

theorem proposition4_direct : L I.f ∧ Generated I.f :=
  ⟨I.proposition4.1,generated I.proposition4.2⟩

#print axioms proposition4_direct
end FirstBatch.Circuits
