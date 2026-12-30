import FirstBatch.VI.DetCache
import FirstBatch.VI.Deterministic

/-!
# VI, Theorem 7.2 — the one-way inclusion

The source is the same bounded register model with a read-only input
head. Each round consults the current cell, possibly keeping the head
stationary. The endmarker n returns false without a probe. The machine
has the length and the current position even while the head is stationary.
It can ignore the bit on a work-only step.
-/

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Order

/-- `target` computes the new state. A zero `move` keeps the current
position and a nonzero one moves the head right by one cell. The current
head position is available to either term at variable 0. -/
structure Reader where
  power : Nat
  guesses : Nat
  target : Bool → Term
  move : Bool → Term

namespace Reader

variable (M : Reader)

def shell : Program := ⟨M.power,M.guesses,.literal false,M.target true,M.target false⟩

def dest (n i q v : Nat) (b : Bool) := (M.target b).eval ((regs n q v).push i)

def step (n i q v : Nat) (b : Bool) :=
  if (M.move b).eval ((regs n q v).push i) = 0 then i else min n (i+1)

theorem step_range {n i} (hi : i ≤ n) (q v b) :
    i ≤ M.step n i q v b ∧ M.step n i q v b ≤ n := by
  unfold step
  split <;> omega

inductive Run {n} (x : Tape n) : Nat → Nat → List (Fin n) → Prop
  | done {i} : Run x i 1 []
  | go {i q v w} : i ≤ n → q < M.shell.cap n → live q → v < M.shell.branching n →
      Run x (M.step n i q v (bits x i)) (M.dest n i q v (bits x i)) w →
      Run x i q (ask n i ++ w)

def language : Language := fun n x => ∃ w : List (Fin n), M.Run x 0 0 w

def instr (n i q v : Nat) : Action :=
  if q < M.shell.cap n then
    ⟨i,fun b => box n (M.step n i q v b) false (M.dest n i q v b)⟩
  else Probe.skip n 2

def act (e : Env) : Action :=
  let n := e.length
  let r := e.here
  if r < 3 then Probe.skip n (box n 0 false 0)
  else M.instr n (((r-3)/2)%(n+1)) (((r-3)/2)/(n+1)) e.choice

theorem instr_fixed {i q : Env → Nat} (hi : Num i) (hq : Num q) :
    Inst (fun e => M.instr e.length (i e) (q e) e.choice) := by
  have env := (Well.regs len hq guess).push hi
  unfold instr
  apply Inst.pick (hq.lt (Num.cap M.shell len)) _ (Inst.skip len (Num.k 2))
  refine ⟨hi,fun b => ?_⟩
  have s := ((env.eval (M.move b)).eq (Num.k 0)).pick hi (len.min (hi.add (Num.k 1)))
  exact Num.box len s (Bit.k false) (env.eval (M.target b))

theorem compiled : Inst M.act := by
  have p := (state.sub (Num.k 3)).div (Num.k 2)
  exact Inst.pick (state.lt (Num.k 3))
    (Inst.skip len (Num.box len (Num.k 0) (Bit.k false) (Num.k 0)))
    (M.instr_fixed (p.mod (len.add (Num.k 1))) (p.div (len.add (Num.k 1))))

def rules (C : Nat → Nat) := flat C M.shell.branching M.act

variable {M} {n i q v k : Nat} {x : Tape n} {w : List (Fin n)} {C : Nat → Nat}

theorem Run.ordered (h : M.Run x i q w) :
    Buffer.ordered w ∧ ∀ a ∈ w, i ≤ a.val := by
  induction h with
  | done => exact ⟨List.Pairwise.nil,fun a h => by cases h⟩
  | @go i q v w hi _ _ _ _ ih =>
    have g := (M.step_range hi q v (bits x i)).1
    have lo : ∀ a ∈ w, i ≤ a.val := fun a h => Nat.le_trans g (ih.2 a h)
    by_cases e : i < n
    · rw [ask,dif_pos e,List.singleton_append]
      refine ⟨List.pairwise_cons.mpr ⟨lo,ih.1⟩,?_⟩
      intro a h
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_refl _
      · exact lo _ h
    · rw [ask,dif_neg e,List.nil_append]
      exact ⟨ih.1,lo⟩

theorem unpack (hi : i ≤ n) (l : live q) (v) :
    M.act (regs n (box n i false q) v) = M.instr n i q v := by
  rw [box,if_pos l]
  have h : ¬frame n i false q < 3 := by unfold frame; omega
  have u : (frame n i false q-3)/2=(n+1)*q+i := by simp [frame]
  have le : i<n+1 := Nat.lt_succ_of_le hi
  simp only [act,regs,if_neg h,u,Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt le,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt le]

theorem valid (hi : i ≤ n) (l : live q) (h : q < M.shell.cap n) (v) :
    (M.rules C).reads n (box n i false q) v = ask n i ∧
    (M.rules C).jump x (box n i false q) v =
      box n (M.step n i q v (bits x i)) false (M.dest n i q v (bits x i)) := by
  simp only [rules,flat,unpack hi l,instr,if_pos h,Action.to]
  trivial

theorem invalid (hi : i ≤ n) (l : live q) (h : ¬q < M.shell.cap n) :
    (M.rules C).jump x (box n i false q) v = 2 := by
  simp only [rules,flat,unpack hi l,instr,if_neg h,Probe.skip,Action.to]

theorem forward (room : ceiling M.shell n ≤ C n) (p : M.Run x i q w) :
    Has (M.rules C) x (box n i false q) w := by
  induction p with
  | done =>
    rw [box_yes]
    exact ⟨0,.done⟩
  | @go i q v w hi hq l hv _ ih =>
    obtain ⟨k,j⟩ := ih
    obtain ⟨a,b⟩ := valid (C:=C) (x:=x) hi l hq v
    have sz := Nat.lt_of_lt_of_le (box_fits (P:=M.shell) hi hq l false) room
    rw [←a]
    exact ⟨k+1,.go sz ((box_live ..).mpr l) hv (by rw [b]; exact j)⟩

theorem backward (hi : i ≤ n) (p : Goes (M.rules C) x k (box n i false q) w) :
    M.Run x i q w := by
  induction k generalizing q i w with
  | zero =>
    generalize e : box n i false q = a at p
    cases p
    rw [(box_one ..).mp e]
    exact .done
  | succ k ih =>
    cases p with
    | @go _ _ v u _ l hv z =>
      have a := (box_live ..).mp l
      have ok : q < M.shell.cap n := Classical.byContradiction fun no => z.not_two (invalid hi a no)
      obtain ⟨p,b⟩ := valid (C:=C) (x:=x) hi a ok v
      rw [b] at z
      rw [p]
      exact .go hi ok a hv (ih (M.step_range hi _ _ _).2 z)

theorem start (room : ceiling M.shell n ≤ C n) :
    Has (M.rules C) x 0 w ↔ Has (M.rules C) x (box n 0 false 0) w := by
  have s : 0 < C n := Nat.lt_of_lt_of_le (Nat.succ_pos _) room
  apply Sim.silent (R:=M.rules C) (n:=n) s init_live (Nat.pow_pos (by omega : 0 < n+2))
  · intro v
    simp [rules,flat,act,regs,Probe.skip]
  · intro v
    simp [rules,flat,act,regs,Probe.skip,Action.to]

theorem compile (M : Reader) :
    ∃ A : Program, A.guesses = M.guesses ∧
      ∀ {n} (x : Tape n) w, Success A x w ↔ M.Run x 0 0 w := by
  obtain ⟨u,hu⟩ := ceiling_poly M.shell
  obtain ⟨A,_,_,g,r⟩ := write_program M.compiled u M.guesses
  refine ⟨A,g,?_⟩
  intro n x w
  let C := fun m : Nat => (m+2)^(u+2)
  have h : ceiling M.shell n ≤ C n :=
    Nat.le_trans (hu n) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [counted,r]
  change Has (M.rules C) x 0 w ↔ _
  rw [start h]
  exact ⟨fun ⟨_,z⟩ => backward (Nat.zero_le n) z,forward h⟩

end Reader

def OneWay : ClassOf := fun f => ∃ M : Reader, M.language = f

theorem oneWay_increasing : Phase7B.Sub OneWay OnePass := by
  rintro f ⟨M,rfl⟩
  apply Buffer.weak_to_onePass
  obtain ⟨A,_,e⟩ := M.compile
  refine ⟨A,?_,?_⟩
  · funext n x
    apply propext
    rw [Success.language]
    exact exists_congr (e x)
  · rintro n x ⟨w,a⟩
    exact ⟨w,a,((e x w).mp a).ordered.1⟩

theorem halves_deterministic : D (fun _ => 0) halves := by
  have e := Verifier.realizes (a:=compareBits) (f:=halves) halves_ok
  refine ⟨_,rfl,?_,e⟩
  rintro n x ⟨t,h⟩
  refine ⟨t,h,?_⟩
  have q := ((Program.test_exact compareBits x t).mp h).2
  rw [q,reads_halves]
  exact Nat.le_of_eq ((zero_cost _).mpr (distinct (Nat.le_refl _)).1)

/-- Theorem 7.2 in the uniform word-register model, also witnessing that
the same deterministic program achieves zero rereads for half equality. -/
theorem ordered_separation :
    Phase7B.Sub OneWay OnePass ∧ Phase7B.Proper OnePass RO ∧
      L halves ∧ D (fun _ => 0) halves ∧ ¬ OnePass halves :=
  ⟨oneWay_increasing,Order.proper,in_RO.1,halves_deterministic,no_pass⟩

#print axioms ordered_separation
end FirstBatch.VI
