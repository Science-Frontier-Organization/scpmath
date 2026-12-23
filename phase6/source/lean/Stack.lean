import Std

/- Arbitrary read words on layers. This file assumes only the displayed finite
   expansion or disjoint-path hypotheses, not any branching-program lower bound. -/
namespace Phase6B.Stack
open Classical
noncomputable section

def card (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => card P n + if P n then 1 else 0

theorem empty_count (P : Nat → Prop) (n : Nat) (no : ∀ j < n, ¬ P j) :
    card P n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [card, if_neg (no n (Nat.lt_succ_self n)), Nat.add_zero]
    exact ih (fun j hj => no j (by omega))

theorem single_count (P : Nat → Prop) (n : Nat)
    (inj : ∀ i < n, ∀ j < n, P i → P j → i=j) : card P n ≤ 1 := by
  induction n with
  | zero => simp [card]
  | succ n ih =>
    rw [card]
    by_cases h : P n
    · have z := empty_count P n (fun j hj hp => by
        have := inj n (by omega) j (by omega) h hp
        omega)
      simp [z,h]
    · rw [if_neg h, Nat.add_zero]
      exact ih (fun i hi j hj => inj i (by omega) j (by omega))

theorem subadd (P Q R : Nat → Prop) (n : Nat)
    (imp : ∀ i < n, P i → Q i ∨ R i) :
    card P n ≤ card Q n + card R n := by
  induction n with
  | zero => simp [card]
  | succ n ih =>
    have recu := ih (fun i hi => imp i (by omega))
    have last := imp n (by omega)
    simp only [card]
    by_cases h : P n
    · rw [if_pos h]
      rcases last h with q | r
      · rw [if_pos q]
        omega
      · rw [if_pos r]
        omega
    · rw [if_neg h]
      omega

theorem complement (P : Nat → Prop) (n : Nat) :
    card P n + card (fun j => ¬ P j) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [card]
    by_cases h : P n <;> simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> omega

variable {V : Type}
def Seen (x : Nat → V) (a b : Nat) (v : V) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ x t = v

def count (x p : Nat → V) (w a b : Nat) :=
  card (fun j => Seen x a b (p j)) w

theorem count_nil (x p : Nat → V) (w a : Nat) : count x p w a a = 0 := by
  apply empty_count
  intro j _ h
  obtain ⟨t,ht,ht',_⟩ := h
  omega

theorem cut (x p : Nat → V) (w a b c : Nat) :
    count x p w a c ≤ count x p w a b + count x p w b c := by
  apply subadd
  intro i _ h
  obtain ⟨t,ha,hc,he⟩ := h
  by_cases h : t < b
  · exact .inl ⟨t,ha,h,he⟩
  · exact .inr ⟨t,by omega,hc,he⟩

def Distinct (p : Nat → V) (w : Nat) : Prop :=
  ∀ i < w, ∀ j < w, p i = p j → i=j

theorem increment {p : Nat → V} {w : Nat} (hp : Distinct p w)
    (x : Nat → V) (a b : Nat) :
    count x p w a (b+1) ≤ count x p w a b + 1 := by
  apply Nat.le_trans (cut x p w a b (b+1))
  apply Nat.add_le_add_left
  apply single_count
  intro i hi j hj u v
  obtain ⟨t,h1,h2,et⟩ := u
  obtain ⟨s,h3,h4,es⟩ := v
  rw [show s=t by omega] at es
  exact hp i hi j hj (et.symm.trans es)

theorem reach {p : Nat → V} {w : Nat} (hp : Distinct p w)
    (x : Nat → V) (a b r : Nat) (ab : a ≤ b) (en : r ≤ count x p w a b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ count x p w a t = r := by
  induction b with
  | zero =>
    have aa : a=0 := by omega
    subst a
    rw [count_nil] at en
    exact ⟨0,by omega,by omega,by rw [count_nil]; omega⟩
  | succ b ih =>
    by_cases h : a=b+1
    · rw [← h,count_nil] at en
      exact ⟨a,by omega,by omega,by rw [count_nil]; omega⟩
    by_cases m : r ≤ count x p w a b
    · obtain ⟨t,h1,h2,e⟩ := ih (by omega) m
      exact ⟨t,h1,by omega,e⟩
    · have := increment hp x a b
      exact ⟨b+1,ab,by omega,by omega⟩

variable {P : Nat → Nat → V} {x : Nat → V} {w r H T : Nat}

theorem long_word (rr : 0 < r)
    (ports : ∀ i ≤ H, Distinct (P i) w)
    (transfer : ∀ (i a b : Nat), i < H → a ≤ b → b ≤ T →
      r ≤ count x (P (i+1)) w a b → 2*r ≤ count x (P i) w a b)
    (j a b : Nat) (level : j ≤ H) (ab : a ≤ b) (bound : b ≤ T)
    (many : 2*r ≤ count x (P j) w a b) : a + 2^j ≤ b := by
  induction j generalizing a b with
  | zero =>
    by_cases e : a=b
    · subst b
      rw [count_nil] at many
      omega
    · simp
      omega
  | succ i ih =>
    obtain ⟨t,h1,h2,e⟩ := reach (ports (i+1) level) x a b r ab (by omega)
    have h3 := cut x (P (i+1)) w a t b
    have u := transfer i a t (by omega) h1 (by omega) (by omega)
    have v := transfer i t b (by omega) h2 bound (by omega)
    have left := ih a t (by omega) h1 (by omega) u
    have right := ih t b (by omega) h2 bound v
    rw [Nat.pow_succ]
    omega

theorem thin_segment (rr : 0 < r)
    (ports : ∀ i ≤ H, Distinct (P i) w)
    (cover : 2*r ≤ count x (P H) w 0 T)
    (short : T < 2^H) :
    ∃ i a b, i < H ∧ a ≤ b ∧ b ≤ T ∧ r ≤ count x (P (i+1)) w a b ∧
      count x (P i) w a b < 2*r := by
  apply Classical.byContradiction
  intro no
  have pass : ∀ (i a b : Nat), i < H → a ≤ b → b ≤ T →
      r ≤ count x (P (i+1)) w a b → 2*r ≤ count x (P i) w a b := by
    intro i a b hi h1 h2 h3
    exact Nat.le_of_not_lt (fun u => no ⟨i,a,b,hi,h1,h2,h3,u⟩)
  have := long_word rr ports pass H 0 T (by omega) (by omega) (by omega) cover
  omega

def ParentOf (E : V → V → Prop) (P : Nat → Nat → V)
    (w i : Nat) (B : Nat → Prop) (j : Nat) : Prop :=
  ∃ k, k < w ∧ B k ∧ E (P i j) (P (i+1) k)

def Expands (E : V → V → Prop) (P : Nat → Nat → V) (w r H : Nat) : Prop :=
  ∀ i < H, ∀ B, r ≤ card B w → w ≤ card (ParentOf E P w i B) w + r

def Boundary (E : V → V → Prop) (x : Nat → V) (a b : Nat) (u : V) : Prop :=
  ¬Seen x a b u ∧ ∃ v, E u v ∧ Seen x a b v

theorem dense_boundary {E : V → V → Prop} (rr : 0 < r)
    (ports : ∀ i ≤ H, Distinct (P i) w)
    (cover : 2*r ≤ count x (P H) w 0 T)
    (short : T < 2^H) (expand : Expands E P w r H) :
    ∃ i a b, i < H ∧ a ≤ b ∧ b ≤ T ∧
      w ≤ card (fun j => Boundary E x a b (P i j)) w + 3*r := by
  obtain ⟨i,a,b,hi,h1,h2,h3,h4⟩ := thin_segment rr ports cover short
  refine ⟨i,a,b,hi,h1,h2,?_⟩
  let active := fun k => Seen x a b (P (i+1) k)
  have big := expand i hi active h3
  have part : card (ParentOf E P w i active) w ≤ count x (P i) w a b +
      card (fun j => Boundary E x a b (P i j)) w := by
    apply subadd
    intro j _ h
    by_cases hit : Seen x a b (P i j)
    · exact .inl hit
    obtain ⟨k,_,hk,arc⟩ := h
    exact .inr ⟨hit,P (i+1) k,arc,hk⟩
  omega

#print axioms thin_segment
#print axioms dense_boundary

/- A path stays in the designated layer C. All paths are indexed simultaneously.
   C includes the two endpoint port sets and all edge subdivisions of that layer. -/
inductive Walk (E : V → V → Prop) (D : V → Prop) : V → V → Prop
  | refl {v} : D v → Walk E D v v
  | step {u v z} : D u → E u v → Walk E D v z → Walk E D u z

theorem crossing {E : V → V → Prop} {D : V → Prop} {u v : V} {a b : Nat}
    (path : Walk E D u v) (start : ¬Seen x a b u) (stop : Seen x a b v) :
    ∃ z, D z ∧ Boundary E x a b z := by
  induction path with
  | refl => exact False.elim (start stop)
  | @step u v z mem arc _ ih =>
    by_cases hit : Seen x a b v
    · exact ⟨u,mem,start,v,arc,hit⟩
    · exact ih hit stop

def Linked (E : V → V → Prop) (P : Nat → Nat → V) (C : Nat → V → Prop)
    (w r H : Nat) : Prop :=
  ∀ i < H, ∀ A B, r ≤ card A w → r ≤ card B w →
    ∃ D : Fin r → V → Prop,
      (∀ k z, D k z → C i z) ∧
      (∀ k j z, D k z → D j z → k = j) ∧
      ∀ k, ∃ u v, u < w ∧ v < w ∧ A u ∧ B v ∧ Walk E (D k) (P i u) (P (i+1) v)

theorem stack_boundary {E : V → V → Prop} {C : Nat → V → Prop} (rr : 0 < r)
    (fits : 3*r ≤ w) (ports : ∀ i ≤ H, Distinct (P i) w)
    (cover : 2*r ≤ count x (P H) w 0 T)
    (short : T < 2^H) (links : Linked E P C w r H) :
    ∃ i a b, i < H ∧ a ≤ b ∧ b ≤ T ∧
       ∃ pick : Fin r → V, (∀ k, C i (pick k) ∧ Boundary E x a b (pick k)) ∧
         ∀ j k, pick j = pick k → j=k := by
  obtain ⟨i,a,b,hi,h1,h2,h3,h4⟩ := thin_segment rr ports cover short
  refine ⟨i,a,b,hi,h1,h2,?_⟩
  let A := fun j => ¬Seen x a b (P i j)
  let B := fun j => Seen x a b (P (i+1) j)
  have enough : r ≤ card A w := by
    have add : count x (P i) w a b + card A w = w :=
      complement (fun j => Seen x a b (P i j)) w
    omega
  obtain ⟨D,sub,disjoint,paths⟩ := links i hi A B enough h3
  have witnesses : ∀ k, ∃ z, D k z ∧ Boundary E x a b z := by
    intro k
    obtain ⟨u,v,_,_,ha,hb,t⟩ := paths k
    exact crossing t ha hb
  let pick := fun k => Classical.choose (witnesses k)
  have spec : ∀ k, D k (pick k) ∧ Boundary E x a b (pick k) :=
    fun k => Classical.choose_spec (witnesses k)
  refine ⟨pick,fun k => ⟨sub k _ (spec k).1,(spec k).2⟩,?_⟩
  intro j k eq
  exact disjoint j k _ (spec j).1 (eq.symm ▸ (spec k).1)

#print axioms stack_boundary

end
end Phase6B.Stack
