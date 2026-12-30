import FirstBatch.I.Circuits

/-!
A deterministic length computation is a fixed arithmetic register loop.
Its only initial input is the binary length, and its entire working state is
one number bounded by a fixed power of n+2. No input probes are available.
The first-order register terms are those of the existing word-program model.
-/
namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe

def Binary (F : Nat → Nat → Nat) : Prop :=
  ∀ {a b : Env → Nat}, Num a → Num b → Num (fun e => F (a e) (b e))

structure Loop where
  exponent : Nat
  test : Nat → Nat → Nat
  move : Nat → Nat → Nat
  out : Nat → Nat → Nat
  test_term : Binary test
  move_term : Binary move
  out_term : Binary out

namespace Loop
def space (A : Loop) (n : Nat) := (n+2)^A.exponent

inductive Run (A : Loop) (n : Nat) : Nat → Nat → Prop
  | stop {s} : s < A.space n → A.test n s = 0 → Run A n s (A.out n s)
  | step {s m} : s < A.space n → A.test n s ≠ 0 → Run A n (A.move n s) m → Run A n s m

theorem unique {A : Loop} {n s m v} (h : A.Run n s m) (w : A.Run n s v) : m=v := by
  induction h generalizing v with
  | stop _ t => cases w with
    | stop => rfl
    | step _ ht => exact False.elim (ht t)
  | step _ t _ ih => cases w with
    | stop _ ht => exact False.elim (t ht)
    | step _ _ z => exact ih z

theorem space_term (A : Loop) : Length A.space := (len.add (Num.k 2)).pow A.exponent

theorem output_bound (A : Loop) {K} (r : ∀ n, A.Run n 0 (K n)) : Poly K := by
  obtain ⟨t,ht⟩ := A.out_term len state
  have b : Poly (fun n => n + A.space n) := Poly.size.add (Poly.pow _)
  apply (Term.limit_poly b t).mono
  intro n
  suffices ∀ s v, A.Run n s v → v ≤ t.limit (n+A.space n) from this 0 _ (r n)
  intro s v run
  induction run with
  | @stop s hs _ =>
    have fit : Term.Fits (regs n s 0) (n+A.space n) :=
      ⟨Nat.le_add_right ..,by change s ≤ _; omega,Nat.zero_le _,fun _ => Nat.zero_le _⟩
    exact Nat.le_trans (Nat.le_of_eq (ht (regs n s 0)).symm) (Term.bounded fit _)
  | step _ _ _ ih => exact ih

def after (A : Loop) (F : Nat → Nat → Nat) (h : Binary F) : Loop :=
  { A with out := fun n s => F n (A.out n s)
           out_term := fun a b => h a (A.out_term a b) }

theorem after_run {A : Loop} {n s m} (r : A.Run n s m)
    {F : Nat → Nat → Nat} (h : Binary F) :
    (A.after F h).Run n s (F n m) := by
  induction r with
  | stop hs ht => exact Run.stop (A:=A.after F h) hs ht
  | step hs ht _ ih => exact Run.step hs ht ih
end Loop

def LogMap (K : Nat → Nat) := ∃ A : Loop, ∀ n, A.Run n 0 (K n)

theorem LogMap.poly {K} (h : LogMap K) : Poly K :=
  h.choose.output_bound h.choose_spec

theorem LogMap.post {K} (h : LogMap K) {F : Nat → Nat → Nat} (t : Binary F) :
    LogMap (fun n => F n (K n)) :=
  ⟨h.choose.after F t, fun n => Loop.after_run (h.choose_spec n) t⟩

theorem term_length {K} (h : Length K) : LogMap K := by
  obtain ⟨t,ht⟩ := h
  have out : Binary (fun n _ => K n) := by
    intro a b ha _
    obtain ⟨u,hu⟩ := (Well.regs ha (Num.k 0) (Num.k 0)).eval t
    exact ⟨u,fun e => (hu e).trans (ht _)⟩
  let A : Loop := ⟨0,fun _ _ => 0,fun _ _ => 0,fun n _ => K n,
    fun _ _ => Num.k 0,fun _ _ => Num.k 0,out⟩
  exact ⟨A,fun n => Loop.Run.stop (A:=A) (by simp [Loop.space,A]) rfl⟩

/-- First successful value of a bounded search. -/
theorem scan {K : Nat → Nat} (poly : Poly K) (test : Nat → Nat → Nat)
    (t : Binary test) (ok : ∀ n s, test n s = 0 ↔ K n ≤ s) : LogMap K := by
  obtain ⟨d,b⟩ := poly
  let A : Loop := ⟨d+1,test,fun _ s => s+1,fun _ s => s,t,
    fun _ b => b.add (Num.k 1),fun _ b => b⟩
  refine ⟨A,fun n => ?_⟩
  have room : K n < A.space n := by
    apply Nat.lt_of_le_of_lt (b n)
    exact Nat.pow_lt_pow_of_lt (by omega) (Nat.lt_succ_self _)
  have find (k s : Nat) (e : s+k=K n) : A.Run n s (K n) := by
    induction k generalizing s with
    | zero =>
      have eq : s=K n := by omega
      subst s
      exact Loop.Run.stop (A:=A) room ((ok ..).mpr (Nat.le_refl _))
    | succ k ih =>
      exact .step (by omega) (fun a => by have := (ok n s).mp a; omega)
        (ih (s+1) (by omega))
  exact find (K n) 0 (by omega)

/-- A logspace-uniform gate generator can execute a fixed number of deterministic
length loops before it emits the finite parity tree. -/
inductive Chain : (Nat → Nat) → Prop
  | base {K} : LogMap K → Chain K
  | comp {U K} : Chain U → LogMap K → Chain (fun n => U (K n))

def AC (f : Language) : Prop :=
  ∃ (a : Formula) (K : Nat → Nat), Circuits.Parallel a ∧ Chain K ∧ (∀ n, K n ≤ n) ∧
    ∀ n x, a.eval (window (K n) x) (Program.initialEnv (K n)) = true ↔ f n x

theorem of_uniform {f} (h : Circuits.UniformAC f) : AC f := by
  obtain ⟨a,K,p,c,le,h⟩ := h
  exact ⟨a,K,p,.base (term_length c),le,h⟩

theorem ac_prefix {K f} (hk : LogMap K) (le : ∀ n, K n ≤ n)
    (h : AC f) : AC (changed K f) := by
  obtain ⟨a,U,p,u,v,c⟩ := h
  refine ⟨a,_,p,.comp u hk,fun n => Nat.le_trans (v _) (le n),?_⟩
  intro n x
  rw [← Circuits.window_comp (v (K n)) x]
  exact c _ _

theorem realize_ac {f} (h : AC f) :
    ∃ (d : Nat) (C : Nat → Circuits.Tree), (∀ n, (C n).within d n) ∧
      Poly (fun n => (C n).gates) ∧ (∀ n x, (C n).eval x = true ↔ f n x) := by
  obtain ⟨a,K,p,_,le,ok⟩ := h
  let C := fun n => Circuits.emit (K n) (Program.initialEnv (K n)) a
  have sh (n) : (C n).within (Circuits.depth a) n :=
    Circuits.emit_within a (le n) _ (Nat.le_refl _)
  refine ⟨_,C,sh,?_,?_⟩
  · refine ⟨2 * Circuits.depth a,fun n => Nat.le_trans (Circuits.Tree.polynomial _ (sh n)) ?_⟩
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    rw [Nat.pow_two,Nat.mul_add]
    omega
  · intro n x
    unfold C
    rw [Circuits.emit_eval p]
    exact ok n x

#print axioms scan
#print axioms ac_prefix
#print axioms realize_ac
end FirstBatch.VI
