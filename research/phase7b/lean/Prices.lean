import WordBounds

/- Unit operations on polynomially bounded words. The scheduled price includes
   both branches, list scans of the old table, and every iteration of 'any'.
   Numeric multiplication and division are word operations, not bit steps. -/
namespace Phase7B
open Uniform

def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tally f k + (f k + 1)

theorem tally_le (f : Nat → Nat) (k a : Nat) (h : ∀ i, i<k → f i ≤ a) :
    tally f k ≤ k*(a+1) := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [tally,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i l => h _ (Nat.lt_succ_of_lt l)))
      (Nat.add_le_add_right (h k (Nat.lt_succ_self k)) 1)

def Uniform.Term.ops : Term → Nat
  | .var i => i+1
  | .len | .state | .guess | .val _ => 1
  | .add a b | .sub a b | .div a b | .mul a b | .mod a b => a.ops + b.ops + 1
  | .high a => a.ops+1
  | .cond a b u v => a.ops + b.ops + u.ops + v.ops + 1

namespace Uniform.Formula
def price (n : Nat) (e : Env) : Formula → Nat
  | .literal _ => 1
  | .lt a b => a.ops+b.ops+1
  | .read t => t.ops+1
  | .both _ a b => price n e a + price n e b + 1
  | .fold _ _ t a =>
    t.ops + 2 + tally (fun i => price n (e.push i) a) (min n (t.eval e))

def budget (n : Nat) : Formula → Nat
  | .literal _ => 1
  | .lt a b => a.ops+b.ops+1
  | .read t => t.ops+1
  | .both _ a b => budget n a + budget n b + 1
  | .fold _ _ t a => t.ops + 2 + n*(budget n a+1)

theorem price_le (n : Nat) (e : Env) (f : Formula) : f.price n e ≤ f.budget n := by
  induction f generalizing e with
  | literal | lt | read => exact Nat.le_refl _
  | both _ _ _ a b => exact Nat.add_le_add_right (Nat.add_le_add (a e) (b e)) _
  | fold _ _ t g a =>
    apply Nat.add_le_add_left
    exact Nat.le_trans (tally_le _ _ (g.budget n) (fun i _ => a (e.push i)))
      (Nat.mul_le_mul_right _ (Nat.min_le_left ..))

theorem price_poly (f : Formula) : Poly (fun n => f.budget n) := by
  induction f with
  | literal | lt | read => exact Poly.konst _
  | both _ _ _ a b => exact (a.add b).add (Poly.konst 1)
  | fold _ _ t _ a =>
    exact (Poly.konst (t.ops+2)).add (Poly.size.mul (a.add (Poly.konst 1)))
end Uniform.Formula

namespace Table.Expr

def price (n w : Nat) (e : Env) : Expr → Nat
  | .atom f => f.price n e
  | .old t => t.ops+w+1
  | .join _ a b => price n w e a + price n w e b + 1
  | .ite f a b => f.price n e + price n w e a + price n w e b + 1
  | .any g a => g+2+tally (fun i => price n w (choose e i) a) ((n+2)^g)

def budget (n w : Nat) : Expr → Nat
  | .atom f => f.budget n
  | .old t => t.ops+w+1
  | .join _ a b => budget n w a + budget n w b + 1
  | .ite f a b => f.budget n + budget n w a + budget n w b + 1
  | .any g a => g+2+(n+2)^g * (budget n w a+1)

theorem price_le (n w : Nat) (e : Env) (t : Expr) : t.price n w e ≤ t.budget n w := by
  induction t generalizing e with
  | atom f => exact f.price_le _ _
  | old => exact Nat.le_refl _
  | join _ _ _ a b => exact Nat.add_le_add_right (Nat.add_le_add (a e) (b e)) _
  | ite f _ _ a b =>
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (f.price_le _ _) (a e)) (b e)) _
  | any g f a =>
    exact Nat.add_le_add_left (tally_le _ _ (f.budget n w) (fun i _ => a (choose e i))) _

theorem price_poly {w : Nat → Nat} (p : Poly w) (t : Expr) :
    Poly (fun n => t.budget n (w n)) := by
  induction t with
  | atom f => exact f.price_poly
  | old t => exact ((Poly.konst t.ops).add p).add (Poly.konst 1)
  | join _ _ _ a b => exact (a.add b).add (Poly.konst 1)
  | ite f _ _ a b => exact ((f.price_poly.add a).add b).add (Poly.konst 1)
  | any g _ a => exact (Poly.konst (g+2)).add ((Poly.pow g).mul (a.add (Poly.konst 1)))

end Table.Expr

namespace Table.Machine
variable (A : Machine)
def rowPrice (n : Nat) :=
  tally (fun i => A.update.price n (A.cells n) (slot n i)) (A.cells n)
def price (n : Nat) :=
  A.spacePower+A.timePower+5 + A.cells n + A.rounds n*(A.rowPrice n + 1)

theorem price_poly : Poly A.price := by
  have w : Poly A.cells := Poly.pow _
  have rowP : Poly A.rowPrice :=
    (w.mul ((A.update.price_poly w).add (Poly.konst 1))).mono fun n =>
      tally_le _ _ _ (fun i _ => A.update.price_le n _ (slot n i))
  exact ((Poly.konst _).add w).add ((Poly.pow _).mul (rowP.add (Poly.konst 1)))

#print axioms price_poly
end Table.Machine
end Phase7B
