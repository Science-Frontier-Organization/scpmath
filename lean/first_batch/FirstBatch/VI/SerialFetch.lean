import FirstBatch.VI.SerialIndex

/-! One fixed counter routine computes the request at the current position.
Registers 0 and 3 retain length and position. Register 1 holds the simulated
machine state, then its answer. Register 2 holds its loop test. Register 4
is kept zero between writes. All temporary registers start at 5. -/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

namespace Fetch
open Counter Function

def src : Sources := ⟨0,1,3,fun _ => 4⟩
theorem below : src.Below 5 := ⟨by decide,by decide,by decide,fun _ => show 4 < 5 by decide⟩

structure Spec (A : Loop) where
  test : Term
  move : Term
  out : Term
  test_ok : ∀ n i a, test.eval (regs n a i) = A.test (Keys.pair n i) a
  move_ok : ∀ n i a, move.eval (regs n a i) = A.move (Keys.pair n i) a
  out_ok : ∀ n i a, out.eval (regs n a i) = A.out (Keys.pair n i) a

theorem spec_exists (A : Loop) : Nonempty (Spec A) := by
  have z : Num (fun e => Keys.pair e.length e.choice) := ((len.add guess).pow 2).add len
  obtain ⟨t,ht⟩ := A.test_term z state
  obtain ⟨m,hm⟩ := A.move_term z state
  obtain ⟨o,ho⟩ := A.out_term z state
  exact ⟨t,m,o,fun n i a => ht (regs n a i),fun n i a => hm (regs n a i),
    fun n i a => ho (regs n a i)⟩

variable {A : Loop} (S : Spec A) {n k i a m b N : ℕ} {x : Tape N} {r : Counter.R}

def size (A : Loop) (n b : ℕ) := n + b + A.space (Keys.pair n b)
def need (A : Loop) (n b : ℕ) (t : Term) := 2*(t.limit (size A n b)+1)

structure Room (n b k : ℕ) : Prop where
  one : 1 < k
  width : b < k
  test : need A n b S.test < k
  move : need A n b S.move < k
  out : need A n b S.out < k

theorem room_poly {M : ℕ → ℕ} (h : LogMap M) :
    ∃ d, ∀ n k, (n+2)^d ≤ k → Room S n (M n) k := by
  have u := Keys.encode LogMap.identity h
  have hb : Poly (fun n => size A n (M n)) :=
    (Poly.size.add h.poly).add (((u.add (.const 2)).power A.exponent).poly)
  have w (t : Term) : Poly (fun n => need A n (M n) t) :=
    (Poly.konst 2).mul ((Term.limit_poly hb t).add (Poly.konst 1))
  obtain ⟨d,p⟩ := (((((Poly.konst 2).add h.poly).add (w S.test)).add (w S.move)).add (w S.out))
  refine ⟨d,fun n k e => ?_⟩
  have t := (p n).trans e
  dsimp only at t
  constructor <;> omega

structure Holds (n i a : ℕ) (r : Counter.R) : Prop where
  size : r 0 = n
  state : r 1 = a
  index : r 3 = i
  blank : r 4 = 0

theorem reads (hr : Holds n i a r) : src.Reads (regs n a i) r :=
  ⟨hr.size,hr.state,hr.index,fun _ => hr.blank⟩

theorem bound (hi : i ≤ b) (ha : a < A.space (Keys.pair n i)) :
    Term.Fits (regs n a i) (size A n b) := by
  have h : A.space (Keys.pair n i) ≤ A.space (Keys.pair n b) :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (pair_mono n hi) _) _
  refine ⟨?_,?_,?_,fun _ => Nat.zero_le _⟩ <;> simp only [regs,size] <;> omega

theorem update_state (t : Term) (hr : Holds n i a r) (hi : i ≤ b)
    (ha : a < A.space (Keys.pair n i)) (hk : need A n b t < k) :
    ∃ s, Exec k x (assign src 5 1 t) r s [] ∧ Holds n i (t.eval (regs n a i)) s := by
  obtain ⟨s,v,f⟩ := exec_assign (x:=x) t below (by decide : 1 < 5) (reads hr) (bound hi ha) hk
  refine ⟨s,v,?_,?_,?_,?_⟩
  · rw [f 0 (by decide)]
    exact hr.size
  · rw [f 1 (by decide),update_self]
  · rw [f 3 (by decide)]
    exact hr.index
  · rw [f 4 (by decide)]
    exact hr.blank

theorem test_state (hr : Holds n i a r) (hi : i ≤ b)
    (ha : a < A.space (Keys.pair n i)) (hk : Room S n b k) :
    ∃ s, Exec k x (assign src 5 2 S.test) r s [] ∧
      Holds n i a s ∧ s 2 = A.test (Keys.pair n i) a := by
  obtain ⟨s,v,f⟩ := exec_assign (x:=x) S.test below (by decide : 2 < 5)
    (reads hr) (bound hi ha) hk.test
  refine ⟨s,v,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [f 0 (by decide)]
    exact hr.size
  · rw [f 1 (by decide)]
    exact hr.state
  · rw [f 3 (by decide)]
    exact hr.index
  · rw [f 4 (by decide)]
    exact hr.blank
  · rw [f 2 (by decide),update_self,S.test_ok]

def iter := Code.loop 2 (.seq (assign src 5 1 S.move) (assign src 5 2 S.test))
def routine := Code.seq (assign src 5 2 S.test) (.seq (iter S) (assign src 5 1 S.out))

@[simp] theorem routine_det : (routine S).det = true := by
  simp [routine,iter,Code.det]

theorem reduce (v : A.Run (Keys.pair n i) a m) (hr : Holds n i a r) (hi : i ≤ b)
    (ht : r 2 = A.test (Keys.pair n i) a) (hk : Room S n b k) :
    ∃ s, Exec k x (iter S) r s [] ∧ ∃ y, Holds n i y s ∧
      y < A.space (Keys.pair n i) ∧ A.out (Keys.pair n i) y = m := by
  induction v generalizing r with
  | stop hs e => exact ⟨r,.stop (ht.trans e),_,hr,hs,rfl⟩
  | @step z₀ _ hs e v ih =>
    obtain ⟨u,z,h⟩ := update_state (x:=x) S.move hr hi hs hk.move
    rw [S.move_ok] at h
    have good : A.move (Keys.pair n i) z₀ < A.space (Keys.pair n i) := by cases v <;> assumption
    obtain ⟨w,y,l,g⟩ := test_state (x:=x) S h hi good hk
    obtain ⟨s,v',j⟩ := ih l g
    exact ⟨s,.step (ht.symm ▸ e) (z.before y) v',j⟩

theorem computes (hk : Room S n b k) (hi : i ≤ b) (hr : Holds n i 0 r)
    (v : A.Run (Keys.pair n i) 0 m) :
    ∃ s, Exec k x (routine S) r s [] ∧ Holds n i m s := by
  have good : 0 < A.space (Keys.pair n i) := Nat.pow_pos (by omega : 0 < Keys.pair n i + 2)
  obtain ⟨s,h,t,g⟩ := test_state (x:=x) S hr hi good hk
  obtain ⟨u,j,a,r,ha,y⟩ := reduce (x:=x) S v t hi g hk
  obtain ⟨w,y',q⟩ := update_state (x:=x) S.out r hi ha hk.out
  rw [S.out_ok,y] at q
  exact ⟨w,h.before (j.before y'),q⟩

end Fetch
end FirstBatch.VI.Serial
