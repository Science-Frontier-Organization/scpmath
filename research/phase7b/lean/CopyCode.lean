import Copies

namespace Phase7B.Copy
open Uniform Probe

/- Round i uses block i only. The step is charged even if its probe is
   out of range. Two unused bits per block keep all length equations regular. -/
def loc (m n i q : Nat) :=
  if live q then 3+((m+1)*((m+1)*q+i)+n) else q
def stopBound (m : Nat) := 4+((m+1)*((m+1)*m+m)+m)

theorem loc_yes (m n i) : loc m n i 1=1 := if_neg (by simp [live])
theorem loc_live (m n i q) : live (loc m n i q) ↔ live q := by
  unfold loc
  split
  · next h => exact iff_of_true (later (by omega)) h
  · exact Iff.rfl
theorem loc_one (m n i q) : loc m n i q=1 ↔ q=1 := by
  unfold loc
  split
  · next h => exact iff_of_false (by omega) h.1
  · exact Iff.rfl

theorem loc_fits {m n i q} (hn : n≤m) (hi : i≤m) (hq : q≤m) :
    loc m n i q < stopBound m := by
  have u := Nat.add_le_add (Nat.mul_le_mul_left (m+1) hq) hi
  have w := Nat.mul_le_mul_left (m+1) u
  unfold loc stopBound
  split <;> omega

def beginAt (P : Program) (m v : Nat) : Action :=
  skip m (if size P v=m then loc m v 0 0 else 2)

def tick (P : Program) (a : Term) (m n i q v : Nat) : Action :=
  let e := regs n q v
  if i<P.cap n ∧ q<P.cap n ∧ v<P.branching n then
    ⟨addr m n i (a.eval e),fun b => loc m n (i+1) ((if b then P.yes else P.no).eval e)⟩
  else skip m 2

def run (P : Program) (a : Term) (e : Env) : Action :=
  let m := e.length
  let p := e.here
  let u := p-3
  if p<3 then beginAt P m e.choice else
    tick P a m (u%(m+1)) ((u/(m+1))%(m+1)) ((u/(m+1))/(m+1)) e.choice

theorem begin_ok (P : Program) (a : Term) (m v) :
    run P a (regs m 0 v)=beginAt P m v := by simp [run,regs]

theorem step_ok {P : Program} (a : Term) {n i q} (hi : i≤P.cap n) (l : live q) (v) :
    run P a (regs (size P n) (loc (size P n) n i q) v)=tick P a (size P n) n i q v := by
  let m := size P n
  have hn : n<size P n+1 := Nat.lt_succ_of_le (room P n).2
  have ix : i<size P n+1 := Nat.lt_succ_of_le (Nat.le_trans hi (room P n).1)
  have h : ¬loc (size P n) n i q<3 := by rw [loc,if_pos l]; omega
  have u : loc (size P n) n i q-3=(size P n+1)*((size P n+1)*q+i)+n := by
    rw [loc,if_pos l,Nat.add_sub_cancel_left]
  simp only [run,regs,if_neg h,u,Nat.mul_add_div (Nat.succ_pos _),
    Nat.div_eq_of_lt hn,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hn,
    Nat.div_eq_of_lt ix,Nat.mod_eq_of_lt ix]

variable {m n i q : Env → Nat}

theorem loc_num (x : Num m) (y : Num n) (j : Num i) (k : Num q) :
    Num (fun e => loc (m e) (n e) (i e) (q e)) := by
  let b := x.add (Num.k 1)
  exact k.active.pick ((Num.k 3).add ((b.mul ((b.mul k).add j)).add y)) k

theorem tick_fixed (P : Program) (a : Term) (x : Num n) (y : Num i) (u : Num q) :
    Inst (fun e => tick P a e.length (n e) (i e) (q e) e.choice) := by
  have he := Well.regs x u guess
  have t := he.eval a
  have c := Num.cap P x
  have ok := (y.lt c).meet ((u.lt c).meet (guess.lt (Num.branching P x)))
  unfold tick
  apply Inst.pick ok _ (Inst.skip len (Num.k 2))
  exact ⟨(t.lt x).pick (((x.add (Num.k 2)).mul y).add t) len,
    fun b => loc_num len x (y.add (Num.k 1)) (he.eval (if b then P.yes else P.no))⟩

theorem fixed (P : Program) (a : Term) : Inst (run P a) := by
  have u := state.sub (Num.k 3)
  have d := len.add (Num.k 1)
  have s := (Num.cap P guess).mul (guess.add (Num.k 2))
  have start := Inst.skip len ((s.eq len).pick (loc_num len guess (Num.k 0) (Num.k 0)) (Num.k 2))
  exact Inst.pick (state.lt (Num.k 3)) start
    (tick_fixed P a (u.mod d) ((u.div d).mod d) ((u.div d).div d))

theorem space_poly : Poly stopBound := by
  have d := Poly.size.add (Poly.konst 1)
  exact (Poly.konst 4).add ((d.mul ((d.mul Poly.size).add Poly.size)).add Poly.size)

#print axioms fixed
end Phase7B.Copy
