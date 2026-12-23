import Execution

namespace Phase7B.Uniform

namespace Program
variable (P : Program) {n : Nat}

def test (f : Formula) : Program := ⟨0,0,f,.val 1,.val 2⟩
def initialEnv (n : Nat) : Env := ⟨n,0,0,fun _ => 0⟩

theorem oneChoice (g : P.guesses = 0) (v : P.V n) : v.val = 0 := by
  have e := v.isLt
  simp [branching,g] at e
  exact e

def choiceZero (n : Nat) : P.V n := ⟨0,Nat.pow_pos (by omega)⟩

theorem deterministic (g : P.guesses=0) (x : Tape n) {q t t'}
    (h : P.Macro x q t) (h' : P.Macro x q t') : t=t' := by
  induction h generalizing t' with
  | done =>
    cases h' with
    | done => rfl
    | go ha => exact False.elim (ha.1 rfl)
  | @go q v r ha _ ih =>
    cases h' with
    | done => exact False.elim (ha.1 rfl)
    | @go _ w z _ hz =>
      have he : w=v := Fin.ext ((P.oneChoice g w).trans (P.oneChoice g v).symm)
      subst w
      rw [ih hz]

theorem for_test (f : Formula) (q : (test f).Q n) (v : (test f).V n) (b : Bool) :
    (test f).next n q v b = if b then (test f).yesState n else (test f).noState n := by
  have ht := (test f).room n
  have ho : 1 < (test f).cap n := Nat.lt_trans (by decide) ht
  cases b
  · change (if h : 2 < (test f).cap n then ⟨2,h⟩ else (test f).noState n) = _
    rw [dif_pos ht]
    rfl
  · change (if h : 1 < (test f).cap n then ⟨1,h⟩ else (test f).noState n) = _
    rw [dif_pos ho]
    rfl

theorem round_test (f : Formula) (x : Tape n) (v : (test f).V n) :
    (test f).next n ((test f).start n) v
       ((test f).guard.eval x ((test f).env n ((test f).start n) v)) =
       if f.eval x (initialEnv n) then (test f).yesState n else (test f).noState n := by
  rw [for_test]
  have he : (test f).env n ((test f).start n) v = initialEnv n := by
    unfold env initialEnv
    rw [(test f).oneChoice rfl v]
    rfl
  rw [he]
  rfl

def testTrace (f : Formula) (n : Nat) :=
  trace ((test f).code n ((test f).start n) ((test f).choiceZero n))

theorem test_exact (f : Formula) (x : Tape n) (t) :
    ((test f).system n).Run x ((test f).system n).initial t ↔
      f.eval x (initialEnv n)=true ∧ t=testTrace f n := by
  change ((test f).system n).Run x (.inl ((test f).start n)) t ↔ _
  rw [(test f).exact_trace x ((test f).start n)]
  have yes (h : f.eval x (initialEnv n)=true) :
      (test f).Macro x ((test f).start n) (testTrace f n) := by
    unfold testTrace
    rw [← List.append_nil (trace _)]
    apply Macro.go
    · exact ⟨by change (0:Nat)≠1; decide,by change (0:Nat)≠2; decide⟩
    · rw [round_test f x, if_pos h]
      exact .done
  constructor
  · intro h
    have ok : f.eval x (initialEnv n)=true := by
      by_cases r : f.eval x (initialEnv n)=true
      · exact r
      · generalize he : (test f).start n = q at h
        cases h with
        | done => exact False.elim (by have v := congrArg Fin.val he; exact (by decide : (0:Nat)≠1) v)
        | @go q v r' _ z =>
          subst q
          rw [round_test f x,if_neg r] at z
          generalize he : (test f).noState n = q at z
          cases z with
          | done => exact False.elim (by have v := congrArg Fin.val he; exact (by decide : (2:Nat)≠1) v)
          | go ha => exact False.elim (ha.2 (by rw [← he]; rfl))
    exact ⟨ok,(test f).deterministic rfl x h (yes ok)⟩
  · rintro ⟨h,rfl⟩
    exact yes h

theorem accepts_test (f : Formula) (x : Tape n) :
    (test f).language n x ↔ f.eval x (initialEnv n)=true := by
  change (∃ t, ((test f).system n).Run x ((test f).system n).initial t) ↔ _
  simp only [test_exact]
  exact ⟨fun h => h.choose_spec.1, fun h => ⟨_,h,rfl⟩⟩

end Program

def L : ClassOf := fun f => ∃ P : Program, P.guesses=0 ∧ P.language=f
def NL : ClassOf := fun f => ∃ P : Program, P.language=f
def Limited (k : Nat → Nat) : ClassOf :=
  fun f => ∃ P : Program, P.family.Limited k ∧ P.language=f
def RO := Limited (fun _ => 0)
def RR (d : Nat) := Limited (fun n => n/d)

theorem subset_L : ∀ {f}, L f → NL f := fun ⟨P,_,e⟩ => ⟨P,e⟩
theorem subset_NL (k : Nat → Nat) : ∀ {f}, Limited k f → NL f :=
  fun ⟨P,_,e⟩ => ⟨P,e⟩

theorem lower (k : Nat → Nat) (h : ∃ N, ∀ n, N≤n → k n ≤ quota n) :
    ¬ Limited k hard := fun ⟨P,b,e⟩ => P.family.excludes k b h e

#print axioms Program.accepts_test
#print axioms Program.test_exact
#print axioms lower
end Phase7B.Uniform
