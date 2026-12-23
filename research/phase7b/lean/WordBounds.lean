import Tables

/- No unbounded arithmetic hidden under a comparison or an untaken branch.
   Safe checks every subterm, including all possible loop iterations. -/
namespace Phase7B.Uniform

def truth (op : Logic) : Logic := fun a b =>
  if a then (if b then op true true else op true false)
  else (if b then op false true else op false false)

theorem finite_logic (op : Logic) : truth op = op := by
  funext a b
  cases a <;> cases b <;> rfl

namespace Term

def Safe (e : Env) (W : Nat) (t : Term) : Prop :=
  t.eval e ≤ W ∧
  match t with
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => Safe e W a ∧ Safe e W b
  | .high a => Safe e W a
  | .cond a b u v => Safe e W a ∧ Safe e W b ∧ Safe e W u ∧ Safe e W v
  | .val _ | .len | .state | .guess | .var _ => True

theorem safe {e : Env} {B W : Nat} (fit : Fits e B) (t : Term)
    (h : t.limit B ≤ W) : Safe e W t := by
  induction t with
  | val | len | state | guess | var =>
    rw [Safe]
    exact ⟨Nat.le_trans (bounded fit _) h, trivial⟩
  | add _ _ a b | sub _ _ a b | div _ _ a b | mod _ _ a b =>
    rw [Safe]
    refine ⟨Nat.le_trans (bounded fit _) h,?_⟩
    simp only [limit] at h
    exact ⟨a (by omega),b (by omega)⟩
  | mul u v a b =>
    rw [Safe]
    refine ⟨Nat.le_trans (bounded fit _) h,?_⟩
    simp only [limit] at h
    have hu := Nat.le_mul_of_pos_right (u.limit B+1) (Nat.succ_pos (v.limit B))
    have hv := Nat.le_mul_of_pos_left (v.limit B+1) (Nat.succ_pos (u.limit B))
    exact ⟨a (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hu h)),b (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hv h))⟩
  | high _ a =>
    rw [Safe]
    refine ⟨Nat.le_trans (bounded fit _) h,?_⟩
    simp only [limit] at h
    exact a (by omega)
  | cond _ _ _ _ a b u v =>
    rw [Safe]
    refine ⟨Nat.le_trans (bounded fit _) h,?_⟩
    simp only [limit] at h
    exact ⟨a (by omega),b (by omega),u (by omega),v (by omega)⟩

end Term

namespace Formula
def Safe (e : Env) (W : Nat) : Formula → Prop
  | .literal _ => True
  | .lt a b => a.Safe e W ∧ b.Safe e W
  | .read t => t.Safe e W
  | .both _ a b => Safe e W a ∧ Safe e W b
  | .fold _ _ t a => t.Safe e W ∧ ∀ i, i<e.length → Safe (e.push i) W a

def limit (B : Nat) : Formula → Nat
  | .literal _ => 1
  | .lt a b => a.limit B + b.limit B
  | .read t => t.limit B
  | .both _ a b => limit B a + limit B b
  | .fold _ _ t a => t.limit B + limit B a

theorem safe {e : Env} {B W : Nat} (fit : Term.Fits e B) (a : Formula)
    (h : a.limit B ≤ W) : Safe e W a := by
  induction a generalizing e with
  | literal => trivial
  | lt a b =>
    simp only [limit] at h
    exact ⟨a.safe fit (by omega),b.safe fit (by omega)⟩
  | read t => exact t.safe fit h
  | both _ _ _ a b =>
    simp only [limit] at h
    exact ⟨a fit (by omega),b fit (by omega)⟩
  | fold _ _ t _ a =>
    simp only [limit] at h
    exact ⟨t.safe fit (by omega),fun _ hi => a (Term.push_fits fit hi) (by omega)⟩

theorem small {B : Nat → Nat} (p : Poly B) (a : Formula) :
    Poly (fun n => a.limit (B n)) := by
  induction a with
  | literal => exact Poly.konst _
  | lt a b => exact (a.limit_poly p).add (b.limit_poly p)
  | read t => exact t.limit_poly p
  | both _ _ _ a b => exact a.add b
  | fold _ _ t _ a => exact (t.limit_poly p).add a
end Formula

theorem Program.safe_guards (P : Program) :
    ∃ W, Poly W ∧ ∀ n (q : P.Q n) (v : P.V n),
      let e := P.env n q v
      P.guard.Safe e (W n) ∧ P.yes.Safe e (W n) ∧ P.no.Safe e (W n) := by
  have p := (Poly.size.add (Poly.pow (P.power+2))).add (Poly.pow P.guesses)
  refine ⟨_,(P.guard.small p).add ((P.yes.limit_poly p).add (P.no.limit_poly p)),?_⟩
  intro n q v
  have h := P.env_bound n q v
  exact ⟨P.guard.safe h (Nat.le_add_right ..),
    P.yes.safe h (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..)),
    P.no.safe h (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))⟩

#print axioms finite_logic
#print axioms Program.safe_guards
end Phase7B.Uniform
