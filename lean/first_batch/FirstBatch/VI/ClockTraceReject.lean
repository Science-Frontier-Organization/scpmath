import FirstBatch.VI.ClockTraceMachine
import TapeReplay

/-!
# A guessed rule with a wrong answer

In the archival relational table an edge exists only for the matching
answer. The arithmetic selector first chooses an entry and can reject
after testing its answer. Here we spell out the second convention too.
There are finitely many trials: one per entry plus a silent failed lookup.
The latter also represents every index beyond the end of the list.
The added failure state has no outgoing edges and is never accepting.
-/

namespace FirstBatch.VI.ClockTrace
open Phase7B Phase7B.TapeMachine Phase7B.Probe Phase7B.Uniform
open Phase6B.Shift Halt

variable {A : Machine} {n : ℕ} {x : Tape n} {q r : A.Config n}
  {u t : List (Fin n)} {s : Option (A.Config n)}

def trials (A : Machine) (n : ℕ) : System n (Option (A.Config n)) where
  initial := some (A.start n)
  final s := match s with
    | some p => A.accepts n p
    | none => False
  internal s z := match s,z with
    | some p,some q => (A.system n).internal p q
    | some p,none => ¬ A.accepts n p
    | none,_ => False
  query s i b z := match s,z with
    | some p,some q => (A.system n).query p i b q
    | some p,none => addressOf p.2.2.2 = i.val ∧ ∃ r, A.goes n p (some (!b)) r
    | none,_ => False

theorem trials_edge :
    edge (trials A n) x (some q) (some r) u ↔ edge (A.system n) x q r u := Iff.rfl

theorem trial_live (e : (A.system n).Run x q t) : (trials A n).Run x (some q) t := by
  induction e with
  | done g => exact .done g
  | @silent _ v _ g _ ih => exact .silent (b:=some v) g ih
  | @probe _ v _ i g _ ih => exact .probe (i:=i) (b:=some v) g ih

theorem trial_drop (e : (trials A n).Run x s t) :
    ∃ p, s = some p ∧ (A.system n).Run x p t := by
  induction e with
  | @done v g =>
    cases v with
    | none => contradiction
    | some p => exact ⟨_,rfl,.done g⟩
  | @silent v z t g _ ih =>
    obtain ⟨p,rfl,h⟩ := ih
    cases v with
    | none => contradiction
    | some p => exact ⟨_,rfl,.silent g h⟩
  | @probe v z t i g _ ih =>
    obtain ⟨p,rfl,h⟩ := ih
    cases v with
    | none => contradiction
    | some p => exact ⟨_,rfl,.probe (i:=i) g h⟩

theorem trials_run : (trials A n).Run x (some q) t ↔ (A.system n).Run x q t := by
  refine ⟨fun e => ?_,trial_live⟩
  obtain ⟨_,eq,h⟩ := trial_drop e
  cases Option.some.inj eq
  exact h

def request (A : Machine) (q : A.Config n) (v : ℕ) :=
  A.action (regs n (A.code n q) v)

def output (A : Machine) {n : ℕ} : Option (A.Config n) → ℕ
  | none => 2
  | some p => A.code n p

theorem outside (A : Machine) (n : ℕ) (p : Raw) (l : List (Rule A.controls)) (v : ℕ)
    (h : l.length ≤ v) : A.selectRule n p l v = skip n 2 := by
  induction l generalizing v with
  | nil => rfl
  | cons r l ih =>
    rw [List.length_cons] at h
    rw [Machine.selectRule,if_neg (by omega)]
    exact ih (v-1) (by omega)

theorem reject_entry {v : ℕ} (active : ¬ A.accepts n q) (bad : (request A q v).to x = 2) :
    edge (trials A n) x (some q) none (ask n (request A q v).atBit) := by
  by_cases hv : (request A q v).atBit < n
  · let i : Fin n := ⟨_,hv⟩
    refine .inr ⟨i,?_,by rw [ask,dif_pos hv]⟩
    change addressOf q.2.2.2 = i.val ∧ ∃ r, A.goes n q (some (!(x i))) r
    have h (v : ℕ) : request A q v = A.selectRule n (A.raw n q) A.rules v :=
      A.code_action _ _ _ active
    obtain e|⟨r,mem,e⟩ := A.of_select n (A.raw n q) A.rules v
    · rw [h,e] at hv
      exact False.elim (Nat.lt_irrefl _ hv)
    by_cases ok : A.valid n (A.raw n q) r
    · obtain ⟨src,see⟩ := (A.match_view _ _ _).mp ok
      have he := (h v).trans (e.trans (A.allowed _ _ _ ⟨src,see⟩))
      cases a : r.answer with
      | none =>
        rw [he,a] at hv
        exact False.elim (Nat.lt_irrefl _ hv)
      | some b =>
        rw [a] at he
        have eq : addressOf q.2.2.2 = i.val := (congrArg Probe.Action.atBit he).symm
        refine ⟨eq,_,active,r,mem,src,see,?_,rfl⟩
        have ne : A.code n (A.applyRule n q r) ≠ 2 := by
          unfold Machine.code Machine.enc Raw.pack
          split <;> omega
        rw [he] at bad
        simp only [Machine.checkAnswer,Probe.Action.to,bits,eq,dif_pos i.isLt,
          Fin.eta] at bad
        have err : x i ≠ b := by
          intro hb
          rw [if_pos hb] at bad
          exact ne bad
        rw [a]
        cases b <;> cases z : x i <;> simp_all
    · rw [h,e,Machine.useRule,if_neg ok] at hv
      exact False.elim (Nat.lt_irrefl _ hv)
  · exact .inl ⟨active,by rw [ask,dif_neg hv]⟩

theorem move_edge (e : A.move x q r t) : edge (A.system n) x q r t := by
  obtain ⟨a,y,f⟩ := e
  cases a with
  | none => exact .inl ⟨.inl y,f⟩
  | some b =>
    obtain ⟨z,rfl⟩ := f
    by_cases h : addressOf q.2.2.2 < n
    · rw [bits,dif_pos h] at z
      subst b
      exact .inr ⟨⟨_,h⟩,⟨rfl,y⟩,by rw [ask,dif_pos h]⟩
    · rw [bits,dif_neg h] at z
      subst b
      exact .inl ⟨.inr ⟨Nat.le_of_not_gt h,y⟩,by rw [ask,dif_neg h]⟩

/-- The selector's actual read, including a failed answer prediction. -/
theorem request_edge (active : ¬ A.accepts n q) (v : ℕ) :
    ∃ z, edge (trials A n) x (some q) z (ask n (request A q v).atBit) ∧
      (request A q v).to x = output A z := by
  by_cases bad : (request A q v).to x = 2
  · exact ⟨none,reject_entry active bad,bad⟩
  obtain ⟨r,m,e⟩ := Machine.find_move v active bad
  exact ⟨some r,trials_edge.mpr (move_edge m),e⟩

/-- Every edge, including a final failing test, has a finite selector
index. There is no need to know whether its destination can accept. -/
theorem edge_request (e : edge (trials A n) x (some q) s t) :
    ¬ A.accepts n q ∧ ∃ v ≤ A.rules.length, ask n (request A q v).atBit = t ∧
      (request A q v).to x = output A s := by
  cases s with
  | some r =>
    have m : A.move x q r t := by
      rcases trials_edge.mp e with ⟨k,rfl⟩|⟨_,g,rfl⟩
      · exact Machine.internal_move k
      · exact Machine.query_move g
    obtain ⟨a,v,h,g,k⟩ := Machine.find_choice m
    exact ⟨a,v,Nat.le_of_lt h,g,k⟩
  | none =>
    rcases e with ⟨e,rfl⟩|⟨i,⟨eq,r,h,r',mem,src,see,ans,_⟩,rfl⟩
    · change ¬ A.accepts n q at e
      refine ⟨e,A.rules.length,le_rfl,?_⟩
      rw [request,A.code_action _ _ _ e,outside A _ _ _ _ le_rfl]
      exact ⟨no_ask n,rfl⟩
    · obtain ⟨v,l,sel⟩ := A.rule_at (n:=n) (r:=A.raw n q) mem
      refine ⟨h,v,Nat.le_of_lt l,?_⟩
      rw [request,A.code_action _ _ _ h,sel,A.allowed n q r' ⟨src,see⟩,ans]
      simp [Machine.checkAnswer,Probe.Action.to,bits,ask,eq,i.isLt,output]

/-- Arithmetic selectors start here at an encoded table configuration.
The initial conversion from control zero is silent. The extra index
`rules.length` represents a failed lookup, as shown by `outside`. -/
inductive Attempts (A : Machine) (x : Tape n) :
    ℕ → ℕ → List (Fin n) → ℕ → Prop
  | stop (p) : Attempts A x p p [] 0
  | step {p v r t k} : live p → v ≤ A.rules.length →
      Attempts A x ((A.action (regs n p v)).to x) r t k →
      Attempts A x p r (ask n (A.action (regs n p v)).atBit ++ t) (k+1)

variable {k : ℕ}

theorem prefix_attempts {z : Option (A.Config n)}
    (e : Prefix (trials A n) x s z t k) :
    Attempts A x (output A s) (output A z) t k := by
  induction e with
  | empty => exact .stop _
  | @step s y z u t k g _ ih =>
    cases s with
    | none =>
      rcases g with ⟨g,_⟩|⟨_,g,_⟩ <;> contradiction
    | some q =>
      obtain ⟨active,v,l,r,g⟩ := edge_request g
      rw [← r]
      refine Attempts.step (p:=A.code n q) (v:=v) (later (A.code_live n q active).1) l ?_
      change Attempts A x ((request A q v).to x) (output A z) t k
      rw [g]
      exact ih

theorem attempts_prefix {p r : ℕ} (e : Attempts A x p r t k) (s : Option (A.Config n))
    (h : p = output A s) : ∃ z, Prefix (trials A n) x s z t k ∧ output A z = r := by
  induction e generalizing s with
  | stop => exact ⟨_,.empty _,h.symm⟩
  | @step p v r t k a _ _ ih =>
    subst p
    cases s with
    | none => exact False.elim (a.2 rfl)
    | some q =>
      have active : ¬ A.accepts n q := mt (A.code_one n q).mpr a.1
      obtain ⟨y,g,j⟩ := request_edge (x:=x) active v
      obtain ⟨z,e,eq⟩ := ih y j
      exact ⟨z,.step g e,eq⟩

theorem attempts_iff {r : ℕ} :
    Attempts A x (output A s) r t k ↔
      ∃ z, Prefix (trials A n) x s z t k ∧ output A z = r := by
  constructor
  · exact fun h => attempts_prefix h _ rfl
  · rintro ⟨_,f,rfl⟩
    exact prefix_attempts f

theorem output_reject (s : Option (A.Config n)) : output A s = 2 ↔ s = none := by
  cases s with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some p =>
    simp only [output,Machine.code,Machine.enc,Raw.pack]
    split <;> simp
    omega

end FirstBatch.VI.ClockTrace
