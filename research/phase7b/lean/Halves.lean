import ProbeNormal

/- A simple ordered-versus-random access example. The last bit at odd
   length is ignored. -/
namespace Phase7B.Order
open Uniform Probe

def halves : Language := fun n x =>
  ∀ i : Fin (n/2), bits x i.val = bits x (n/2+i.val)
def half : Term := .div .len (.val 2)
def compareBits : Formula :=
  .fold and true half (.both (fun a b => a==b)
    (.read (.var 0)) (.read (.add half (.var 0))))

theorem halves_ok (n : Nat) (x : Tape n) :
    compareBits.eval x (Program.initialEnv n)=true ↔ halves n x := by
  have le : n/2≤n := Nat.div_le_self ..
  rw [compareBits,Formula.eval,show half.eval (Program.initialEnv n)=n/2 by rfl,
    Nat.min_eq_right le,all_fin,halves]
  apply forall_congr'
  intro i
  rw [Formula.eval,beq_iff_eq]
  rfl

def twin (n i : Nat) := ask n i ++ ask n (n/2+i)

theorem reads_halves (n : Nat) :
    Program.testTrace compareBits n=concat n (twin n) (n/2) := by
  rw [Program.testTrace,Program.trace_code]
  have h : ((Program.test compareBits).choiceZero n).val = 0 :=
    (Program.test compareBits).oneChoice rfl _
  change compareBits.queries n _=_
  simp only [compareBits,Formula.queries,half,Term.eval,Env.push,Program.env,
    Nat.min_eq_right (Nat.div_le_self n 2)]
  rfl

theorem twin_bounds {n i : Nat} (h : i<n/2) :
    (twin n i).Nodup ∧ ∀ j∈twin n i, j.val=i ∨ j.val=n/2+i := by
  have hl : i<n := by omega
  have hr : n/2+i<n := by omega
  simp [twin,ask,hl,hr,Fin.ext_iff]
  all_goals omega

theorem distinct {n k : Nat} (h : k≤n/2) :
    (concat n (twin n) k).Nodup ∧ ∀ j∈concat n (twin n) k, j.val<k ∨
      (n/2≤j.val ∧ j.val<n/2+k) := by
  induction k with
  | zero => simp [concat]
  | succ i ih =>
    have prev := ih (by omega)
    have now := twin_bounds (n:=n) (i:=i) h
    rw [concat]
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨prev.1,now.1,?_⟩
      intro u hu v hv e
      subst v
      have a := prev.2 _ hu
      have b := now.2 _ hv
      omega
    · intro j hj
      rcases List.mem_append.mp hj with l|r
      · have := prev.2 _ l; omega
      · have := now.2 _ r; omega

theorem in_RO : L halves ∧ RO halves := by
  have e := Verifier.realizes (a:=compareBits) (f:=halves) halves_ok
  refine ⟨⟨_,rfl,e⟩,_,?_,e⟩
  rintro n x ⟨t,h⟩
  refine ⟨t,h,?_⟩
  have q := ((Program.test_exact compareBits x t).mp h).2
  rw [q,reads_halves]
  exact Nat.le_of_eq ((zero_cost _).mpr (distinct (Nat.le_refl _)).1)

#print axioms in_RO
end Phase7B.Order
