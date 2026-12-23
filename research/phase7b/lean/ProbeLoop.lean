import ProbePair

namespace Phase7B.Probe
open Uniform

def frame (n i : Nat) (b : Bool) (r : Nat) :=
  3 + 2*((n+1)*r+i) + b.toNat

def cycleTask (op : Logic) (z : Bool) (k : Term) (G : Task) : Task := fun e j =>
  let n := e.length
  if j<3 then skip n (frame n 0 z 0) else
  let b := decide ((j-3)%2=1)
  let i := ((j-3)/2)%(n+1)
  let r := ((j-3)/2)/(n+1)
  if i<min n (k.eval e) then
    if live r then (G (e.push i) r).map (frame n i b)
    else skip n (frame n (i+1) (op b (answer r)) 0)
  else skip n (finish b)

variable (op : Logic) (z : Bool) (k : Term) (G : Task)

theorem frame_live (n i b r) : live (frame n i b r) := later (by unfold frame; omega)

theorem frame_step (e : Env) (i : Nat) (hi : i≤e.length) (b : Bool) (r : Nat) :
    cycleTask op z k G e (frame e.length i b r) =
      if i<min e.length (k.eval e) then
        if live r then (G (e.push i) r).map (frame e.length i b)
        else skip e.length (frame e.length (i+1) (op b (answer r)) 0)
      else skip e.length (finish b) := by
  let j := frame e.length i b r
  have h : ¬ j < 3 := by unfold j frame; omega
  have u : (j-3)/2=(e.length+1)*r+i := by cases b <;> simp [j,frame] <;> omega
  have v : decide ((j-3)%2=1)=b := by cases b <;> simp [j,frame] <;> omega
  have le : i<e.length+1 := Nat.lt_succ_of_le hi
  unfold j at h u v
  simp only [cycleTask,if_neg h,v,u,Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt le,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt le]

def loopBound (A : Nat → Nat) (n : Nat) := 4+2*((n+1)*A n+n)

theorem frame_le {A : Nat → Nat} {n i r} (hi : i≤n) (b : Bool) (hr : r≤A n) :
    frame n i b r ≤ loopBound A n := by
  have t := Nat.mul_le_mul_left (n+1) hr
  cases b <;> simp [frame,loopBound] <;> omega

theorem loop_poly {A} (h : Poly A) : Poly (loopBound A) :=
  (Poly.konst 4).add ((Poly.konst 2).mul
    ((((Poly.size.add (Poly.konst 1)).mul h)).add Poly.size))

theorem loop_ok {a : Formula} {A} (ok : Correct a G A) :
    Correct (.fold op z k a) (cycleTask op z k G) (loopBound A) := by
  intro n x e he
  subst n
  let n := e.length
  let m := min n (k.eval e)
  let U := cycleTask op z k G e
  let vals := fun i => a.eval x (e.push i)
  let pref := foldBits op z vals
  let qs := fun i => a.queries n (e.push i)
  have mn : m≤n := Nat.min_le_left .. 
  have runs (i : Nat) (le : i≤m) :
      Path x U (loopBound A n) (frame n 0 z 0) (frame n i (pref i) 0) (concat n qs i) := by
    induction i with
    | zero => exact .stop (frame_le (Nat.zero_le _) z (Nat.zero_le _))
    | succ i ih =>
      have mid : i≤n := by omega
      have p := ok x (e.push i) rfl
      have w := p.lift (g:=U) (R:=loopBound A n) (frame n i (pref i))
        (fun _ h => frame_le mid _ h) (by
          intro r _ hr
          refine ⟨frame_live ..,?_⟩
          unfold U
          rw [frame_step _ _ _ _ _ _ mid,if_pos (show i<min e.length (k.eval e) from le),if_pos hr])
      have post : Path x U (loopBound A n)
          (frame n i (pref i) (finish (vals i))) (frame n (i+1) (pref (i+1)) 0) [] := by
        apply Path.jump (b:=frame n (i+1) (pref (i+1)) 0) w.last_le (frame_live ..)
        · unfold U
          rw [frame_step _ _ _ _ _ _ mid,if_pos (show i<min e.length (k.eval e) from le),if_neg (halt _),output]
          rfl
        · exact .stop (frame_le (Nat.le_trans le mn) _ (Nat.zero_le _))
      have step := (ih (Nat.le_of_lt le)).link (w.link post)
      rw [List.append_nil] at step
      exact step
  have full := runs m (Nat.le_refl _)
  have quit : Path x U (loopBound A n) (frame n m (pref m) 0) (finish (pref m)) [] := by
    apply Path.jump (b:=finish (pref m)) full.last_le (frame_live ..)
    · unfold U
      rw [frame_step _ _ _ _ _ _ mn,if_neg (Nat.lt_irrefl m)]
    · exact .stop (Nat.le_trans (short _) (by unfold loopBound; omega))
  have y := full.link quit
  rw [List.append_nil] at y
  exact Path.jump (b:=frame n 0 z 0) (Nat.zero_le _) init_live (by simp [cycleTask,n]) y

#print axioms loop_ok
end Phase7B.Probe
