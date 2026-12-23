import Prices
import Reachability

namespace Phase7B.Table
open Uniform

namespace Expr
def Safe (e : Env) (W : Nat) : Expr → Prop
  | .atom f => f.Safe e W
  | .old t => t.Safe e W
  | .join _ a b => Safe e W a ∧ Safe e W b
  | .ite f a b => f.Safe e W ∧ Safe e W a ∧ Safe e W b
  | .any g a => (e.length+2)^g ≤ W ∧ ∀ v, v<(e.length+2)^g → Safe (choose e v) W a

def limit (n B : Nat) : Expr → Nat
  | .atom f => f.limit B
  | .old t => t.limit B
  | .join _ a b => limit n B a + limit n B b
  | .ite f a b => f.limit B + limit n B a + limit n B b
  | .any g a => (n+2)^g + limit n (B+(n+2)^g) a

theorem safe {e : Env} {n B W} (fit : Term.Fits e B) (he : e.length=n)
    (a : Expr) (h : a.limit n B ≤ W) : Safe e W a := by
  induction a generalizing B e with
  | atom f => exact f.safe fit h
  | old t => exact t.safe fit h
  | join _ _ _ a b =>
    simp only [limit] at h
    exact ⟨a fit he (by omega),b fit he (by omega)⟩
  | ite f _ _ a b =>
    simp only [limit] at h
    exact ⟨f.safe fit (by omega),a fit he (by omega),b fit he (by omega)⟩
  | any g _ a =>
    rw [limit] at h
    rw [Safe,he]
    refine ⟨by omega,?_⟩
    intro v hv
    have hh : Term.Fits (choose e v) (B+(n+2)^g) :=
      ⟨Nat.le_trans fit.1 (Nat.le_add_right ..),
       Nat.le_trans fit.2.1 (Nat.le_add_right ..),
       Nat.le_trans (Nat.le_of_lt hv) (Nat.le_add_left ..),
       fun i => Nat.le_trans (fit.2.2.2 i) (Nat.le_add_right ..)⟩
    exact a hh he (by omega)

theorem small {B : Nat → Nat} (p : Poly B) (a : Expr) :
    Poly (fun n => a.limit n (B n)) := by
  induction a generalizing B with
  | atom f => exact f.small p
  | old t => exact t.limit_poly p
  | join _ _ _ a b => exact (a p).add (b p)
  | ite f _ _ a b => exact ((f.small p).add (a p)).add (b p)
  | any g _ a => exact (Poly.pow g).add (a (p.add (Poly.pow g)))
end Expr

theorem Machine.resources (A : Machine) :
    Poly A.cells ∧ Poly A.rounds ∧ Poly A.price ∧
    ∃ W, Poly W ∧ ∀ n (q : Fin (A.cells n)), A.update.Safe (Machine.slot n q.val) (W n) := by
  have w : Poly A.cells := Poly.pow _
  refine ⟨w,Poly.pow _,A.price_poly,_,A.update.small (Poly.size.add w),?_⟩
  intro n q
  have fits : Term.Fits (Machine.slot n q.val) (n+A.cells n) :=
    ⟨Nat.le_add_right ..,Nat.le_trans (Nat.le_of_lt q.isLt) (Nat.le_add_left ..),
      Nat.zero_le _,fun _ => Nat.zero_le _⟩
  exact A.update.safe fits (n:=n) rfl (Nat.le_refl _)

theorem compiler (A : Program) :
    ∃ M : Machine, M.language=A.language ∧ Poly M.price ∧
      ∃ W, Poly W ∧ ∀ n (q : Fin (M.cells n)), M.update.Safe (Machine.slot n q.val) (W n) :=
  ⟨_,A.table_correct,A.table.resources.2.2⟩

#print axioms compiler
#print axioms Machine.resources
end Phase7B.Table
