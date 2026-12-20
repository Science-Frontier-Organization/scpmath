import Std
/- A deterministic acyclic coin decision graph.  D is the coin denominator.
The two errors have a common scaling d (e.g. D raised to the graph height).
A gate reuses any old subgraphs.  No fixed level structure is imposed.
The number of paid (nonterminal) nodes is the length of the list.
Each of the two worlds gives positive probability to each outcome.
-/
namespace Area
abbrev V := Nat × Nat
def Old (d : Nat) (v : V) (l : List V) :=
  v = (d,0) ∨ v = (0,d) ∨ v ∈ l
def Mix (D x a b : Nat) :=
  ∃ u v : Nat, 0 < u ∧ 0 < v ∧ u+v = D ∧ D*x = u*a+v*b

inductive Build (D d : Nat) : List V → Prop where
 | nil : Build D d []
 | step {l : List V} {a b w : V} :
    Build D d l → Old d a l → Old d b l →
    Mix D w.1 a.1 b.1 → Mix D w.2 a.2 b.2 → Build D d (w::l)

variable {D d : Nat}

theorem coord {x a b : Nat} (t : Mix D x a b) :
  a ≤ D*x ∧ b ≤ D*x ∧ (a ≤ x ∨ b ≤ x) := by
  obtain ⟨u,v,hu,hv,e,eq⟩ := t
  have A := Nat.le_mul_of_pos_left a hu
  have B := Nat.le_mul_of_pos_left b hv
  refine ⟨by omega, by omega, ?_⟩
  by_cases H : a ≤ x
  · exact .inl H
  right
  apply Classical.byContradiction
  intro h
  have ax := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge H) hu
  have bx := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) hv
  rw [← e, Nat.add_mul] at eq
  omega

def fits (D d x i : Nat) := x * D^(i+1) ≤ d
def Cell (D d : Nat) (w : V) (i j : Nat) :=
  fits D d w.1 i ∧ fits D d w.2 j
def Corner (D d : Nat) (w : V) (i j : Nat) :=
  Cell D d w i j ∧ ¬fits D d w.1 (i+1) ∧ ¬fits D d w.2 (j+1)

theorem smaller {x y i : Nat} (h : fits D d x i) (t : y ≤ x) : fits D d y i :=
  Nat.le_trans (Nat.mul_le_mul_right _ t) h

theorem lower {x y i : Nat} (h : fits D d x (i+1)) (t : y ≤ D*x) :
    fits D d y i := by
  refine smaller (x := D*x) ?_ t
  unfold fits at *
  rw [Nat.mul_comm D x, Nat.mul_assoc, ← Nat.pow_succ']
  exact h

theorem notLeaf (hd : 0 < d) (hD : 2 ≤ D) (i : Nat) : ¬fits D d d i := by
  have t := Nat.pow_le_pow_right (n:=D) (by omega) (show 1 ≤ i+1 by omega)
  rw [Nat.pow_one] at t
  have e := Nat.mul_lt_mul_of_pos_left (show 1 < D^(i+1) by omega) hd
  rw [Nat.mul_one] at e
  exact Nat.not_le_of_lt e

theorem inRows (hd : 0 < d) (hD : 2 ≤ D) {l : List V} {w : V} {i j : Nat}
    (o : Old d w l) (e : Cell D d w i j) : w ∈ l := by
  rcases o with rfl|rfl|h
  · exact False.elim (notLeaf hd hD i e.1)
  · exact False.elim (notLeaf hd hD j e.2)
  exact h

theorem cover (hd : 0 < d) (hD : 2 ≤ D) {l : List V}
    (r : Build D d l) (i j : Nat) {w : V} (mem : w ∈ l) (c : Cell D d w i j) :
    ∃ v ∈ l, Corner D d v i j := by
  induction r generalizing w with
  | nil => simp at mem
  | @step l a b z r oa ob fx fy ih =>
    have loop : ∀ v : V, v ∈ l → Cell D d v i j → ∃ u ∈ z::l, Corner D d u i j := by
      intro v t e
      obtain ⟨u,hu,k⟩ := ih t e
      exact ⟨u,List.mem_cons.mpr (.inr hu),k⟩
    rcases List.mem_cons.mp mem with rfl|m
    · obtain ⟨xa,xb,ax⟩ := coord fx
      obtain ⟨ya,yb,ay⟩ := coord fy
      by_cases h : fits D d w.1 (i+1)
      · rcases ay with h'|h'
        · have e : Cell D d a i j := ⟨lower h xa, smaller c.2 h'⟩
          exact loop a (inRows hd hD oa e) e
        · have e : Cell D d b i j := ⟨lower h xb, smaller c.2 h'⟩
          exact loop b (inRows hd hD ob e) e
      by_cases g : fits D d w.2 (j+1)
      · rcases ax with h'|h'
        · have e : Cell D d a i j := ⟨smaller c.1 h', lower g ya⟩
          exact loop a (inRows hd hD oa e) e
        · have e : Cell D d b i j := ⟨smaller c.1 h', lower g yb⟩
          exact loop b (inRows hd hD ob e) e
      exact ⟨w,by simp,c,h,g⟩
    · exact loop w m c

theorem down {x i j : Nat} (hD : 2 ≤ D) (t : i ≤ j) (e : fits D d x j) :
    fits D d x i :=
  Nat.le_trans (Nat.mul_le_mul_left x
    (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right t 1))) e

theorem single {x i j : Nat} (hD : 2 ≤ D)
    (a : fits D d x i) (b : fits D d x j)
    (c : ¬fits D d x (i+1)) (e : ¬fits D d x (j+1)) : i=j := by
  have z : ¬ i+1 ≤ j := fun k => c (down hD k b)
  have t : ¬ j+1 ≤ i := fun k => e (down hD k a)
  omega

theorem count (P : V → Nat → Prop) (u : ∀ x i j, P x i → P x j → i=j)
    (n : Nat) (l : List V) (f : ∀ i, i<n → ∃ v ∈ l, P v i) : n ≤ l.length := by
  induction n generalizing l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨w,hw,q⟩ := f n (Nat.lt_succ_self n)
    have e : n ≤ (l.erase w).length := by
      apply ih
      intro i t
      obtain ⟨v,h,g⟩ := f i (by omega)
      have z : v ≠ w := by
        intro k
        subst v
        have a := u w i n g q
        omega
      exact ⟨v,(List.mem_erase_of_ne z).mpr h,g⟩
    rw [List.length_erase_of_mem hw] at e
    have t := List.length_pos_of_mem hw
    omega

/-- Worst errors at most D^(-A) and D^(-B) require at least A*B
    paid nodes. Randomness in this theorem is in the physical outcomes.
    Public or private randomization by the controller can be fixed before
    applying it, with a factor of two loss in the error targets. -/
theorem area (hd : 0 < d) (hD : 2 ≤ D) {l : List V}
    (r : Build D d l) {w : V} (mw : Old d w l) {A B : Nat}
    (hx : w.1 * D^A ≤ d) (hy : w.2 * D^B ≤ d) : A*B ≤ l.length := by
  by_cases z : B=0
  · simp [z]
  have hB : 0<B := by omega
  let P := fun (v : V) (i : Nat) => Corner D d v (i/B) (i%B)
  apply count P
  · intro x i j e t
    have a := single hD e.1.1 t.1.1 e.2.1 t.2.1
    have b := single hD e.1.2 t.1.2 e.2.2 t.2.2
    have k := Nat.div_add_mod i B
    rw [a,b,Nat.div_add_mod] at k
    exact k.symm
  · intro i t
    have x := (Nat.div_lt_iff_lt_mul hB).mpr t
    have y := Nat.mod_lt i hB
    have h : Cell D d w (i/B) (i%B) := by
      exact ⟨Nat.le_trans (Nat.mul_le_mul_left _
               (Nat.pow_le_pow_right (by omega) x)) hx,
             Nat.le_trans (Nat.mul_le_mul_left _
               (Nat.pow_le_pow_right (by omega) y)) hy⟩
    exact cover hd hD r _ _ (inRows hd hD mw h) h

#print axioms area
end Area
