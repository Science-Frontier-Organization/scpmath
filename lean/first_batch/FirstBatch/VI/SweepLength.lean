import FirstBatch.VI.SweepTransducer

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! Compile deterministic length loops to the query-free two-track
model. The finite programs output their integer at position 1. -/
open Counter
namespace Numeric

def src : Sources := ⟨0,1,3,fun _ => 3⟩
theorem below : src.Below 4 := ⟨by decide,by decide,by decide,fun _ => show 3 < 4 by decide⟩

structure Spec (A : Loop) where
  test : Term
  move : Term
  out : Term
  test_ok : ∀ n a, test.eval (regs n a 0) = A.test n a
  move_ok : ∀ n a, move.eval (regs n a 0) = A.move n a
  out_ok : ∀ n a, out.eval (regs n a 0) = A.out n a

theorem spec_exists (A : Loop) : Nonempty (Spec A) := by
  obtain ⟨t,ht⟩ := A.test_term len state
  obtain ⟨m,hm⟩ := A.move_term len state
  obtain ⟨o,ho⟩ := A.out_term len state
  exact ⟨t,m,o,fun n a => ht (regs n a 0),fun n a => hm (regs n a 0),
    fun n a => ho (regs n a 0)⟩

variable {A : Loop} (S : Spec A) {n k a m : ℕ} {x : Tape n} {r : Counter.R}

def size (A : Loop) (n : ℕ) := n + A.space n
def need (A : Loop) (n : ℕ) (t : Term) := 2*(t.limit (size A n)+1)

def Room (n k : ℕ) : Prop :=
  need A n S.test < k ∧ need A n S.move < k ∧ need A n S.out < k

theorem room_poly : ∃ d, ∀ n k, (n+2)^d ≤ k → Room S n k := by
  have hb : Poly (size A) := Poly.size.add (Poly.pow _)
  have h (t : Term) : Poly (fun n => need A n t) :=
    (Poly.konst 2).mul ((Term.limit_poly hb t).add (Poly.konst 1))
  obtain ⟨d,b⟩ := (((h S.test).add (h S.move)).add (h S.out)).add (Poly.konst 1)
  refine ⟨d,fun n k e => ?_⟩
  have r := (b n).trans e
  unfold Room
  dsimp only at r
  omega

def Holds (n a : ℕ) (r : Counter.R) : Prop := r 0 = n ∧ r 1 = a ∧ r 3 = 0

theorem reads (hr : Holds n a r) : src.Reads (regs n a 0) r :=
  ⟨hr.1,hr.2.1,hr.2.2,fun _ => hr.2.2⟩

theorem bound (ha : a < A.space n) : Term.Fits (regs n a 0) (size A n) :=
  ⟨Nat.le_add_right ..,ha.le.trans (Nat.le_add_left ..),Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem update_state (t : Term) (hr : Holds n a r) (ha : a < A.space n)
    (hk : need A n t < k) :
    ∃ s, Exec k x (assign src 4 1 t) r s [] ∧ Holds n (t.eval (regs n a 0)) s := by
  obtain ⟨s,v,f⟩ := exec_assign (x:=x) t below (by decide : 1 < 4) (reads hr) (bound ha) hk
  refine ⟨s,v,?_,?_,?_⟩
  · rw [f 0 (by decide)]
    exact hr.1
  · rw [f 1 (by decide),Function.update_self]
  · rw [f 3 (by decide)]
    exact hr.2.2

theorem test_state (hr : Holds n a r) (ha : a < A.space n) (hk : Room S n k) :
    ∃ s, Exec k x (assign src 4 2 S.test) r s [] ∧ Holds n a s ∧ s 2 = A.test n a := by
  obtain ⟨s,v,f⟩ := exec_assign (x:=x) S.test below (by decide : 2 < 4) (reads hr) (bound ha) hk.1
  refine ⟨s,v,⟨?_,?_,?_⟩,?_⟩
  · rw [f 0 (by decide)]
    exact hr.1
  · rw [f 1 (by decide)]
    exact hr.2.1
  · rw [f 3 (by decide)]
    exact hr.2.2
  · rw [f 2 (by decide),Function.update_self,S.test_ok]

def iterateCode := Code.loop 2 (.seq (assign src 4 1 S.move) (assign src 4 2 S.test))
def routine := Code.seq (assign src 4 2 S.test)
  (.seq (iterateCode S) (assign src 4 1 S.out))

theorem reduce (v : A.Run n a m) (hr : Holds n a r) (ht : r 2 = A.test n a)
    (hk : Room S n k) :
    ∃ s, Exec k x (iterateCode S) r s [] ∧
      ∃ b, Holds n b s ∧ b < A.space n ∧ A.out n b = m := by
  induction v generalizing r with
  | stop hs e => exact ⟨r,.stop (ht.trans e),_,hr,hs,rfl⟩
  | @step a m hs e v ih =>
    obtain ⟨u,z,h⟩ := update_state (x:=x) S.move hr hs hk.2.1
    rw [S.move_ok] at h
    have good : A.move n a < A.space n := by cases v <;> assumption
    obtain ⟨w,y,l,g⟩ := test_state (x:=x) S h good hk
    obtain ⟨s,v',j⟩ := ih l g
    exact ⟨s,.step (ht.symm ▸ e) (z.before y) v',j⟩

theorem computes (hk : Room S n k) (v : A.Run n 0 m) :
    ∃ s, Exec k x (routine S) (init n) s [] ∧ s 1 = m := by
  have ini : Holds n 0 (init n) := by simp [Holds,init]
  have good : 0 < A.space n := Nat.pow_pos (by omega : 0 < n+2)
  obtain ⟨s,b,h,t⟩ := test_state (x:=x) S ini good hk
  obtain ⟨u,j,a,r,ha,g⟩ := reduce (x:=x) S v h t hk
  obtain ⟨w,y,q⟩ := update_state (x:=x) S.out r ha hk.2.2
  rw [S.out_ok,g] at q
  exact ⟨w,b.before (j.before y),q.2.1⟩
end Numeric

theorem length_iff {K : ℕ → ℕ} : LogMap K ↔ TapeMap K := by
  refine ⟨?_,TapeMap.logMap⟩
  rintro ⟨A,h⟩
  obtain ⟨S⟩ := Numeric.spec_exists A
  obtain ⟨d,b⟩ := Numeric.room_poly S
  exact counter_transducer (c:=Numeric.routine S)
    (by simp [Numeric.routine,Numeric.iterateCode,Code.det]) d
    (fun n k e => Numeric.computes S (b n k e) (h n))

#print axioms length_iff
end FirstBatch.VI.Sweep
