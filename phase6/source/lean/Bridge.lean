import EndToEnd

/- Free moves and arbitrary size budgets for the Boolean two-input DAG bound. -/
namespace Phase6B.Bridge
open Classical Phase6B.Binary Phase6B.Guard Phase6B.Family Phase6B.Honest
noncomputable section

variable {Q V : Type} (P : V → List V) (z : V) (M : Machine Q V) (free : Q → Q → Prop)

inductive Walk (f : V → Bool) : Q → Q → Prop
  | refl {p} : Walk f p p
  | cons {p q r} : (physicalStep P M f p q ∨ free p q) → Walk f q r → Walk f p r

def Solves := ∀ f, (∃ s t, M.start s ∧ Walk P M free f s t ∧ M.goal t) ↔
    val P f (output P z)=true

def Thrifty := ∀ f, val P f (output P z)=true →
    ∀ s u v t x a, M.start s → Walk P M free f s u → Valid P x →
    M.edge u x a (read P f a x) v → Walk P M free f v t → M.goal t →
    ∀ y ∈ kids P x, a y = val P f y

theorem empty_pattern (l : List V) : [] ∈ patterns l := by
  induction l with
  | nil => simp [patterns]
  | cons _ _ ih => exact List.mem_append.mpr (.inl ih)

def mark : Machine Q V where
  start := M.start
  goal := M.goal
  edge := fun p x a b q => M.edge p x a b q ∨ (free p q ∧ x = .test z [] 0 ∧ b = true)

theorem moves (f : V → Bool) (s t : Q) :
    Path P (mark z M free) f s t ↔ Walk P M free f s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | cons k _ ih =>
      obtain ⟨x,a,valid,e⟩ := k
      rcases e with edge|silent
      · exact .cons (.inl ⟨x,a,valid,edge⟩) ih
      · exact .cons (.inr silent.1) ih
  · intro h
    induction h with
    | refl => exact .refl
    | cons k _ ih =>
      rcases k with ⟨x,a,valid,e⟩|silent
      · exact .cons ⟨x,a,valid,.inl e⟩ ih
      · exact .cons ⟨.test z [] 0,fun _ => false,⟨empty_pattern _,Nat.zero_le _⟩,
          .inr ⟨silent,rfl,rfl⟩⟩ ih

theorem transfer (ok : Solves P z M free) (hon : Thrifty P z M free) :
    solves P (mark z M free) z ∧ honest P (mark z M free) z := by
  constructor
  · intro f
    rw [← ok f]
    constructor
    · rintro ⟨s,t,a,h,b⟩
      exact ⟨s,t,a,(moves P z M free f s t).mp h,b⟩
    · rintro ⟨s,t,a,h,b⟩
      exact ⟨s,t,a,(moves P z M free f s t).mpr h,b⟩
  · intro f yes s u v t x a ini h valid e g fin
    rcases e with readEdge|⟨_,rfl,_⟩
    · exact hon f yes s u v t x a ini ((moves P z M free f _ _).mp h)
        valid readEdge ((moves P z M free f _ _).mp g) fin
    · simp [kids]

#print axioms transfer

def base := 66*65*cap (64*130+1)

theorem pos_cap (d : Nat) : 0 < 66*65*cap d :=
  Nat.mul_pos (by decide) (Nat.zero_lt_succ (2^d*(d+3)))

theorem positive : 0 < base := pos_cap (64*130+1)

theorem locate (c : Nat) (hc : 0 < c) (m : Nat) (hm : c ≤ m) :
    ∃ r, 0 < r ∧ c*r*r ≤ m ∧ m < c*(r+1)*(r+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction t with
  | zero =>
    refine ⟨1,Nat.zero_lt_succ _,by simp,?_⟩
    omega
  | succ t ih =>
    obtain ⟨r,pos,lo,hi⟩ := ih
    by_cases next : c*(r+1)*(r+1) ≤ c+(t+1)
    · refine ⟨r+1,Nat.zero_lt_succ _,next,?_⟩
      have a := Nat.mul_le_mul_right (r+1) (Nat.mul_le_mul_left c (Nat.le_succ (r+1)))
      have b := Nat.mul_pos hc (Nat.zero_lt_succ (r+1))
      apply Nat.lt_of_le_of_lt (Nat.le_trans (show c+(t+1) ≤ c*(r+1)*(r+1) by omega) a)
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) b
    · exact ⟨r,pos,by omega,by omega⟩

theorem size_bound {r : Nat} (hr : 0 < r) (d : Nat) :
    (64*r+2)*(64*r+1)*d ≤ 66*65*d*r*r := by
  have a : 64*r+2 ≤ 66*r := by omega
  have b : 64*r+1 ≤ 65*r := by omega
  have h : (66*r)*(65*r)*d=66*65*d*r*r := by ac_rfl
  exact h ▸ Nat.mul_le_mul_right d (Nat.mul_le_mul a b)

theorem rate (c : Nat) {m r : Nat} (hr : 0 < r) (h : m < c*(r+1)*(r+1)) :
    m < c*(17*r)*(17*r) := by
  have le : r+1 ≤ 17*r := by omega
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul (Nat.mul_le_mul_left c le) le)

#print axioms locate
#print axioms size_bound
#print axioms rate

theorem all_sizes (m : Nat) (h : base ≤ m) :
    ∃ r, 0 < r ∧ m < base*(17*r)*(17*r) ∧
    ∃ (P : Node (64*r) → List (Node (64*r))) (z : Node (64*r))
      (codes : List (Gate (Node (64*r)))),
    codes.length ≤ m ∧
    Valid P (output P z) ∧
    (∀ x, Valid P x → x ∈ codes) ∧
    (∀ x, (kids P x).length ≤ 2) ∧
    (∀ x, Valid P x → ∀ y ∈ kids P x, Valid P y ∧
      (rank (owner y) < rank (owner x) ∨
       (owner y=owner x ∧ stage P y < stage P x))) ∧
    (∀ f x a b, (∀ y ∈ kids P x, a y=b y) → read P f a x=read P f b x) ∧
    (∀ f x, Valid P x → read P f (val P f) x = val P f x) ∧
    (∀ f, val P f (output P z)=f z) ∧
    (∃ x, Valid P x ∧ ∀ f, read P f (fun _ => true) x = val P f (output P z)) ∧
    (∃ (B : Machine (State (Node (64*r))) (Node (64*r)))
       (states : List (State (Node (64*r)))),
        solves P B z ∧ honest P B z ∧ ∀ q, q ∈ states) ∧
    ∀ (Q : Type) (B : Machine Q (Node (64*r))) (silent : Q → Q → Prop),
      Solves P z B silent → Thrifty P z B silent →
      ∀ states : List Q, (∀ q, q ∈ states) → 2^(17*r) < states.length := by
  obtain ⟨r,hr,lo,hi⟩ := locate base positive m h
  obtain ⟨P,z,L,size,valid,mem,deg,order,loc,ev,out,bit,good,lb⟩ :=
    Phase6B.EndToEnd.separation hr
  refine ⟨r,hr,rate base hr hi,P,z,L,?_,valid,mem,deg,order,loc,ev,out,bit,good,?_⟩
  · exact Nat.le_trans size (Nat.le_trans (size_bound hr _) lo)
  intro R B silent ok th states all
  obtain ⟨ok',th'⟩ := transfer P z B silent ok th
  exact lb R (mark z B silent) ok' th' states all

#print axioms all_sizes

end
end Phase6B.Bridge
