import FirstBatch.VI.SerialTable

/-! A halting deterministic writer cannot emit two distinct suffix
lengths from the same configuration. No polynomial output bound needs
to be assumed. Also, an arithmetic loop may start in any logspace-
computable initial state. -/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

variable {A : Machine} {n : ℕ} {q : A.Config (n+2)} {u : List Bool}

theorem Writes.lengths (w : Writes A n q u) (i : ℕ) (hi : i ≤ u.length) :
    ∃ (r : A.Config (n+2)) (t : List Bool), Writes A n r t ∧ t.length = i := by
  induction w with
  | @done q h => exact ⟨q,[],.done h,by simpa using (Nat.eq_zero_of_le_zero hi).symm⟩
  | @step q r t b h e ih =>
    by_cases y : i ≤ t.length
    · exact ih y
    · have a : (emit (n+2) b (addressOf q.2.2.2)).length ≤ 1 := by
        unfold emit
        split_ifs <;> simp
      exact ⟨q,_,.step b h e,by rw [List.length_append] at hi ⊢;omega⟩

theorem Writes.length_bound (d : Deterministic A) (w : Writes A n q u) :
    u.length + 1 ≤ (n+2+2)^Footprint.coefficient A := by
  have z (i : Fin (u.length+1)) := w.lengths i.val (Nat.le_of_lt_succ i.isLt)
  choose r t h e using z
  have inj : Function.Injective r := by
    intro i j eq
    have g := h i
    rw [eq] at g
    have a := congrArg List.length (g.unique d (h j))
    rw [e,e] at a
    exact Fin.ext a
  have b := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at b
  obtain ⟨b₁,b₂⟩ := Footprint.config_limit A (n+2)
  exact b.trans (b₁.trans b₂)

theorem print_poly {t : ℕ → List Bool} (d : Deterministic A) (h : ∀ n, Prints A n (t n)) :
    Poly (fun n => (t n).length) :=
  ((LogMap.identity.add (.const 4)).power (Footprint.coefficient A)).poly.mono
    (fun n => (Nat.le_succ _).trans (Writes.length_bound d (h n)))

namespace Loaded

def join (A B : Loop) (d : ℕ) : Loop where
  exponent := d
  test n s := if s % 2 = 0 then 1 else B.test n (s/2)
  move n s :=
    if s % 2 = 0 then
      if A.test n (s/2) = 0 then 2*A.out n (s/2)+1 else 2*A.move n (s/2)
    else 2*B.move n (s/2)+1
  out n s := B.out n (s/2)
  test_term := fun a b => ((b.mod (Num.k 2)).eq (Num.k 0)).pick (Num.k 1)
    (B.test_term a (b.div (Num.k 2)))
  move_term := fun a b =>
    ((b.mod (Num.k 2)).eq (Num.k 0)).pick
      (((A.test_term a (b.div (Num.k 2))).eq (Num.k 0)).pick
        (((Num.k 2).mul (A.out_term a (b.div (Num.k 2)))).add (Num.k 1))
        ((Num.k 2).mul (A.move_term a (b.div (Num.k 2)))))
      (((Num.k 2).mul (B.move_term a (b.div (Num.k 2)))).add (Num.k 1))
  out_term := fun a b => B.out_term a (b.div (Num.k 2))

variable {P Q : Loop} {s j m d : ℕ}

theorem second (b : 2*(P.space n + Q.space n) ≤ (n+2)^d)
    (h : Q.Run n s m) : (join P Q d).Run n (2*s+1) m := by
  have room (a) (ha : a < Q.space n) : 2*a+1 < (join P Q d).space n := by
    change 2*a+1 < (n+2)^d
    omega
  have rem (a) : (2*a+1)%2 ≠ 0 := by omega
  have half (a) : (2*a+1)/2 = a := by omega
  induction h with
  | @stop s hs h =>
    rw [show Q.out n s = (join P Q d).out n (2*s+1) by simp only [join,half]]
    exact Loop.Run.stop (room _ hs) (by simp only [join,if_neg (rem _),half,h])
  | step hs h _ ih =>
    refine .step (room _ hs) ?_ ?_
    · simpa only [join,if_neg (rem _),half] using h
    · simpa only [join,if_neg (rem _),half] using ih

theorem first (b : 2*(P.space n + Q.space n) ≤ (n+2)^d)
    (h : P.Run n s j) (g : Q.Run n j m) : (join P Q d).Run n (2*s) m := by
  have room (a) (ha : a < P.space n) : 2*a < (join P Q d).space n := by
    change 2*a < (n+2)^d
    omega
  have rem (a) : 2*a%2 = 0 := by omega
  have half (a) : 2*a/2 = a := by omega
  induction h with
  | stop hs h =>
    refine .step (room _ hs) (by simp [join]) ?_
    simpa only [join,rem,half,h,if_true] using second b g
  | step hs h _ ih =>
    refine .step (room _ hs) (by simp [join]) ?_
    simpa only [join,rem,half,h,if_true,if_false] using ih g

theorem logMap {I F : ℕ → ℕ} (i : LogMap I) (q : ∀ n, Q.Run n (I n) (F n)) :
    LogMap F := by
  obtain ⟨P,h⟩ := i
  have b : Poly (fun n => 2*(P.space n + Q.space n)) :=
    (Poly.konst 2).mul ((Poly.pow _).add (Poly.pow _))
  obtain ⟨d,e⟩ := b
  exact ⟨join P Q d,fun n => first (e n) (h n) (q n)⟩

end Loaded
end FirstBatch.VI.Serial
