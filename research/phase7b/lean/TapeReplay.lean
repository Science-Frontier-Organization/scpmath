import TapeSyntax

namespace Phase7B.TapeMachine.Machine
open Uniform Probe

variable {n : Nat}
def response (x : Tape n) (a : Nat) (ans : Option Bool) (s : List (Fin n)) :=
  match ans with
  | none => s=[]
  | some b => bits x a=b ∧ s=ask n a

def move (A : Machine) (x : Tape n) (q r : A.Config n) (s : List (Fin n)) :=
  ∃ ans, A.goes n q ans r ∧ response x (addressOf q.2.2.2) ans s

theorem check_pass {a b s j} {x : Tape n} (h : response x a b s) :
    ask n (checkAnswer n a b j).atBit=s ∧ (checkAnswer n a b j).to x=j := by
  cases b with
  | none =>
    change s=[] at h
    exact ⟨(no_ask n).trans h.symm,rfl⟩
  | some y =>
    obtain ⟨e,rfl⟩ := h
    simp [checkAnswer,Action.to,e]

theorem check_pass_inv {a b j} {x : Tape n} (h : (checkAnswer n a b j).to x ≠ 2) :
    response x a b (ask n (checkAnswer n a b j).atBit) ∧ (checkAnswer n a b j).to x=j := by
  cases b with
  | none => exact ⟨no_ask n,rfl⟩
  | some y =>
    by_cases h' : bits x a=y
    · simp [checkAnswer,Action.to,h',response]
    · simp [checkAnswer,Action.to,h'] at h

variable {A : Machine} {x : Tape n} {q r : A.Config n} {s t : List (Fin n)}

theorem attach (h : A.move x q r s) (g : (A.system n).Run x r t) :
    (A.system n).Run x q (s++t) := by
  obtain ⟨ans,y,e⟩ := h
  cases ans with
  | none =>
    change s=[] at e
    subst s
    exact .silent (.inl y) g
  | some b =>
    obtain ⟨u,rfl⟩ := e
    by_cases a : addressOf q.2.2.2<n
    · rw [ask,dif_pos a,List.singleton_append]
      rw [bits,dif_pos a] at u
      subst b
      exact .probe ⟨rfl,y⟩ g
    · rw [bits,dif_neg a] at u
      subst b
      rw [ask,dif_neg a]
      exact .silent (.inr ⟨Nat.le_of_not_lt a,y⟩) g

theorem internal_move (h : (A.system n).internal q r) : A.move x q r [] := by
  rcases h with a|⟨b,c⟩
  · exact ⟨none,a,rfl⟩
  · exact ⟨some false,c,by simp [response,bits,ask,Nat.not_lt.mpr b]⟩

theorem query_move {i : Fin n} (h : (A.system n).query q i (x i) r) : A.move x q r [i] := by
  obtain ⟨e,p⟩ := h
  exact ⟨some (x i),p,by simp [response,e,bits,ask,i.isLt]⟩

theorem find_choice (h : A.move x q r s) :
    ¬A.accepts n q ∧ ∃ v, v<A.rules.length ∧
    let u := A.action (regs n (A.code n q) v)
    ask n u.atBit=s ∧ u.to x=A.code n r := by
  obtain ⟨ans,⟨live,t,mem,a,b,e,rfl⟩,g⟩ := h
  obtain ⟨v,hv,k⟩ := A.rule_at (n:=n) (r:=A.raw n q) mem
  refine ⟨live,v,hv,?_⟩
  rw [A.code_action _ _ _ live,k,A.allowed n q t ⟨a,b⟩,e]
  exact check_pass g

theorem find_move (v : Nat) (active : ¬A.accepts n q)
    (h : (A.action (regs n (A.code n q) v)).to x ≠ 2) :
    let u := A.action (regs n (A.code n q) v)
    ∃ r, A.move x q r (ask n u.atBit) ∧ u.to x=A.code n r := by
  rw [A.code_action _ _ _ active] at h ⊢
  rcases A.of_select n (A.raw n q) A.rules v with bad|⟨t,mem,e⟩
  · rw [bad] at h
    exact False.elim (h rfl)
  · rw [e] at h ⊢
    by_cases ok : A.valid n (A.raw n q) t
    · obtain ⟨a,b⟩ := (A.match_view n q t).mp ok
      rw [A.allowed n q t ⟨a,b⟩] at h ⊢
      obtain ⟨z,w⟩ := check_pass_inv h
      exact ⟨_,⟨t.answer,⟨active,t,mem,a,b,rfl,rfl⟩,z⟩,w⟩
    · rw [useRule,if_neg ok] at h
      exact False.elim (h rfl)

#print axioms find_choice
#print axioms find_move
end Phase7B.TapeMachine.Machine
