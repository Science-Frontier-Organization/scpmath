import FirstBatch.VI.Composition

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section


open Compose
namespace LogMap

variable {F G P Q : ℕ → ℕ} {U W : ℕ → ℕ → ℕ}

/-- Run two deterministic machines, keeping the first result.
The body of each loop and the composed state bound are fixed globally. -/
theorem bind (f : LogMap F) (g : LogMap G) (arg : Binary U) (out : Binary W) :
    LogMap (fun n => W (F n) (G (U n (F n)))) := by
  have poly := f.poly
  have polyarg := (f.post arg).poly
  obtain ⟨A,r⟩ := f
  obtain ⟨B,t⟩ := g
  obtain ⟨d,h⟩ := poly
  have base : Poly (radix d) := (Poly.pow d).add (Poly.konst 1)
  have cost : Poly (fun n => B.space (U n (F n))) := by
    obtain ⟨j,p⟩ := polyarg.add (Poly.konst 2)
    refine ⟨j*B.exponent,fun n => ?_⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left (p n) _
  have left : Poly (fun n => before (A.space n)) := (Poly.konst 2).mul (Poly.pow _)
  have right : Poly (fun n => after d n (F n) (B.space (U n (F n)))) :=
    ((Poly.konst 2).mul ((base.mul cost).add ⟨d,h⟩)).add (Poly.konst 1)
  obtain ⟨e,b⟩ := left.add right
  refine ⟨both A B arg out d e, fun n => ?_⟩
  apply first arg out (Nat.le_trans (Nat.le_add_right ..) (b n)) (r n)
  apply second arg out (show F n < radix d n from Nat.lt_succ_of_le (h n))
      (Nat.le_trans (Nat.le_add_left ..) (b n)) (t _)

theorem comp (g : LogMap G) (f : LogMap F) : LogMap (fun n => G (F n)) :=
  f.bind (U:=fun _ v => v) (W:=fun _ w => w) g (fun _ a => a) (fun _ a => a)

theorem combine (f : LogMap F) (g : LogMap G) (op : Binary W) :
    LogMap (fun n => W (F n) (G n)) :=
  f.bind (U:=fun n _ => n) g (fun a _ => a) op

theorem const (c : ℕ) : LogMap (fun _ => c) := term_length (Num.k c)
theorem identity : LogMap (fun n => n) := term_length len

theorem add (f : LogMap F) (g : LogMap G) : LogMap (fun n => F n + G n) :=
  f.combine (W:=Nat.add) g (fun a b => a.add b)
theorem sub (f : LogMap F) (g : LogMap G) : LogMap (fun n => F n - G n) :=
  f.combine (W:=Nat.sub) g (fun a b => a.sub b)
theorem mul (f : LogMap F) (g : LogMap G) : LogMap (fun n => F n * G n) :=
  f.combine (W:=Nat.mul) g (fun a b => a.mul b)
theorem power (f : LogMap F) (d : ℕ) : LogMap (fun n => F n ^ d) :=
  f.post (F:=fun _ v => v^d) (fun _ a => a.pow d)

theorem select (f : LogMap F) (g : LogMap G) (p : LogMap P) (q : LogMap Q) :
    LogMap (fun n => if F n < G n then P n else Q n) := by
  have ind := f.combine (W:=fun a b => if a<b then 1 else 0) g
    (fun a b => (a.lt b).pick (Num.k 1) (Num.k 0))
  have h := (ind.mul p).add (((const 1).sub ind).mul q)
  refine Eq.mp (congrArg LogMap (funext ?_)) h
  intro n
  by_cases e : F n < G n <;> simp [e]

/-- Substitution into *every* register term, including tests and indexed variables. -/
theorem evaluate (e : ℕ → Env) (a : LogMap (fun n => (e n).length))
    (b : LogMap (fun n => (e n).here)) (c : LogMap (fun n => (e n).choice))
    (j : ∀ i, LogMap (fun n => (e n).idx i)) {r : Env → ℕ} (u : Num r) :
    LogMap (fun n => r (e n)) := by
  obtain ⟨t,h⟩ := u
  simp_rw [← h]
  clear h
  induction t with
  | val v => exact const v
  | len => exact a
  | state => exact b
  | guess => exact c
  | var i => exact j i
  | add _ _ x y => exact x.add y
  | sub _ _ x y => exact x.sub y
  | mul _ _ x y => exact x.mul y
  | div _ _ x y => exact x.combine (W:=Nat.div) y (fun u v => u.div v)
  | mod _ _ x y => exact x.combine (W:=Nat.mod) y (fun u v => u.mod v)
  | high _ x => exact x.post (F:=fun _ v => 2^v.log2) (fun _ u => u.high)
  | cond _ _ _ _ x y u v => exact x.select y u v

end LogMap

theorem Chain.log {K} (h : Chain K) : LogMap K := by
  induction h with
  | base f => exact f
  | comp _ g ih => exact ih.comp g

#print axioms LogMap.bind
#print axioms LogMap.evaluate
end
end FirstBatch.VI
