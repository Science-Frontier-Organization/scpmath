import ProbePath

/- Constructibility by closed arithmetic syntax with the machine's registers
   as parameters. No oracle depending on the length. -/
namespace Phase7B.Probe
open Uniform

def Num (a : Env → Nat) := ∃ t : Term, ∀ e, t.eval e = a e
def Pred (p : Env → Prop) := ∃ u v : Term, ∀ e, u.eval e < v.eval e ↔ p e
def Bit (b : Env → Bool) := Pred (fun e => b e=true)
def Inst (f : Env → Action) := Num (fun e => (f e).atBit) ∧ ∀ b, Num (fun e => (f e).send b)
def Well (f : Env → Env) := Num (fun e => (f e).length) ∧ Num (fun e => (f e).here) ∧
  Num (fun e => (f e).choice) ∧ ∀ j, Num (fun e => (f e).idx j)
def Fixed (T : Task) := ∀ {f : Env → Env} {a : Env → Nat}, Well f → Num a →
  Inst (fun e => T (f e) (a e))

variable {a b c d : Env → Nat} {p q : Env → Prop}
variable {r s : Env → Bool} {f : Env → Env} {g h : Env → Action}

theorem Num.k (i : Nat) : Num (fun _ => i) := ⟨.val i,fun _ => rfl⟩
theorem len : Num Env.length := ⟨.len,fun _ => rfl⟩
theorem state : Num Env.here := ⟨.state,fun _ => rfl⟩
theorem guess : Num Env.choice := ⟨.guess,fun _ => rfl⟩
theorem normal : Well (fun e => e) := ⟨len,state,guess,fun i => ⟨.var i,fun _ => rfl⟩⟩

theorem Num.add (u : Num a) (v : Num b) : Num (fun e => a e+b e) := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨.add x y,fun e => by rw [Term.eval,hx,hy]⟩
theorem Num.mul (u : Num a) (v : Num b) : Num (fun e => a e*b e) := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨.mul x y,fun e => by rw [Term.eval,hx,hy]⟩
theorem Num.sub (u : Num a) (v : Num b) : Num (fun e => a e-b e) := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨.sub x y,fun e => by rw [Term.eval,hx,hy]⟩
theorem Num.div (u : Num a) (v : Num b) : Num (fun e => a e/b e) := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨.div x y,fun e => by rw [Term.eval,hx,hy]⟩
theorem Num.mod (u : Num a) (v : Num b) : Num (fun e => a e%b e) := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨.mod x y,fun e => by rw [Term.eval,hx,hy]⟩
theorem Num.high (u : Num a) : Num (fun e => 2^(a e).log2) := by
  obtain ⟨x,hx⟩ := u
  exact ⟨.high x,fun e => by rw [Term.eval,hx]⟩
theorem Num.lt (u : Num a) (v : Num b) : Pred (fun e => a e<b e) := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨x,y,fun e => by rw [hx,hy]⟩

theorem Pred.pick (hp : Pred p) [d : ∀ e, Decidable (p e)] (u : Num a) (v : Num b) :
    Num (fun e => if p e then a e else b e) := by
  obtain ⟨i,j,hij⟩ := hp
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨.cond i j x y,fun e => by simp only [Term.eval,hij,hx,hy]⟩

theorem Pred.neg (hp : Pred p) : Pred (fun e => ¬p e) := by
  obtain ⟨i,j,h⟩ := hp
  refine ⟨j,.add i (.val 1),?_⟩
  intro e
  simp only [←h,Term.eval]
  omega

theorem Pred.meet (hp : Pred p) (hq : Pred q) : Pred (fun e => p e ∧ q e) := by
  classical
  have u := (Num.k 0).lt (hp.pick (hq.pick (Num.k 1) (Num.k 0)) (Num.k 0))
  obtain ⟨i,j,he⟩ := u
  refine ⟨i,j,fun e => ?_⟩
  rw [he]
  by_cases a : p e <;> by_cases b : q e <;> simp [a,b]

theorem Num.eq (u : Num a) (v : Num b) : Pred (fun e => a e=b e) := by
  have he : (fun e => a e=b e)=(fun e => ¬ a e<b e ∧ ¬ b e<a e) :=
    funext fun e => propext (by omega)
  rw [he]
  exact (u.lt v).neg.meet (v.lt u).neg

theorem Num.min (u : Num a) (v : Num b) : Num (fun e => Min.min (a e) (b e)) := by
  have he : (fun e => Min.min (a e) (b e))=(fun e => if a e<b e then a e else b e) :=
    funext fun e => by split <;> omega
  rw [he]
  exact (u.lt v).pick u v

theorem Num.pow (u : Num a) (j : Nat) : Num (fun e => a e ^ j) := by
  induction j with
  | zero => simpa using Num.k 1
  | succ j ih => simpa only [Nat.pow_succ] using ih.mul u

theorem Well.eval (hf : Well f) (t : Term) : Num (fun e => t.eval (f e)) := by
  induction t with
  | val i => exact Num.k i
  | len => exact hf.1
  | state => exact hf.2.1
  | guess => exact hf.2.2.1
  | var i => exact hf.2.2.2 i
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | div _ _ u v => exact u.div v
  | mod _ _ u v => exact u.mod v
  | high _ u => exact u.high
  | cond _ _ _ _ i j u v => exact (i.lt j).pick u v

theorem Well.push (hf : Well f) (u : Num a) : Well (fun e => (f e).push (a e)) := by
  refine ⟨hf.1,hf.2.1,hf.2.2.1,?_⟩
  rintro (_|i)
  · exact u
  · exact hf.2.2.2 i

theorem Pred.dec (hp : Pred p) [∀ e, Decidable (p e)] :
    Bit (fun e => decide (p e)) := by simpa [Bit]

theorem Bit.toNat (hr : Bit r) : Num (fun e => (r e).toNat) := by
  have he : (fun e => (r e).toNat)=(fun e => if r e=true then 1 else 0) :=
    funext fun e => by cases r e <;> rfl
  rw [he]
  exact Pred.pick hr (Num.k 1) (Num.k 0)

theorem Bit.k (b : Bool) : Bit (fun _ => b) := by
  cases b
  · exact ⟨.val 1,.val 0,fun _ => by simp [Term.eval]⟩
  · exact ⟨.val 0,.val 1,fun _ => by simp [Term.eval]⟩

theorem Bit.pick (hr : Bit r) (u : Num a) (v : Num b) :
    Num (fun e => if r e then a e else b e) := Pred.pick hr u v

theorem Bit.logic (op : Logic) (hr : Bit r) (hs : Bit s) :
    Bit (fun e => op (r e) (s e)) := by
  let val := fun x y => Num.k (op x y).toNat
  have m := hr.pick (hs.pick (val true true) (val true false))
                    (hs.pick (val false true) (val false false))
  have he : (fun e => op (r e) (s e)=true) =
      (fun e => (if r e then (if s e then (op true true).toNat else (op true false).toNat)
                 else (if s e then (op false true).toNat else (op false false).toNat))=1) := by
    funext e
    cases r e <;> cases s e <;> simp
  unfold Bit
  rw [he]
  exact m.eq (Num.k 1)

theorem Inst.skip (u : Num a) (v : Num b) : Inst (fun e => Probe.skip (a e) (b e)) :=
  ⟨u,fun _ => v⟩
theorem Inst.pick (hp : Pred p) [∀ e, Decidable (p e)] (u : Inst g) (v : Inst h) :
    Inst (fun e => if p e then g e else h e) := by
  refine ⟨?_,fun b => ?_⟩
  · simpa only [apply_ite Action.atBit] using hp.pick u.1 v.1
  · simpa only [apply_ite (fun a : Action => a.send b)] using hp.pick (u.2 b) (v.2 b)

theorem Inst.map (u : Inst g) {enc : Env → Nat → Nat}
    (k : ∀ {w}, Num w → Num (fun e => enc e (w e))) :
    Inst (fun e => (g e).map (enc e)) := ⟨u.1,fun b => k (u.2 b)⟩

#print axioms Well.eval
end Phase7B.Probe
