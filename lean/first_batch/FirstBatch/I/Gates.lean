import FirstBatch.I.Circuits

/-!
Gate addresses of depth k are pairs (k,p), in which p is the base-(n+2)
code for the k outgoing child numbers, starting at the least significant
digit. A fixed number of length-bounded registers suffices for the whole
address. Its two components are available in the state and choice registers.
-/

namespace FirstBatch.Circuits
open Phase7B Phase7B.Uniform Phase7B.Probe


inductive Field where
  | kind
  | arity
  | wire
  | value (left right : Bool)

/-- Zero kind means no gate. Kinds 1 through 5 denote constant, input,
binary table, parity and conjunction. Four value queries give a truth table. -/
def label (t : Tree) (q : Field) : Nat :=
  match t, q with
  | .const _, .kind => 1
  | .input _, .kind => 2
  | .pair .., .kind => 3
  | .fan p .., .kind => if p then 4 else 5
  | .pair .., .arity => 2
  | .fan _ k _, .arity => k
  | .input i, .wire => i
  | .const b, .value _ _ => b.toNat
  | .pair op .., .value x y => (op x y).toNat
  | _, _ => 0

def nextGate : Tree → Nat → Option Tree
  | .pair _ a b, i => if i < 2 then (if i = 0 then some a else some b) else none
  | .fan _ k f, i => if i < k then some (f i) else none
  | _, _ => none

def follow (t : Tree) : List Nat → Option Tree
  | [] => some t
  | i :: is => (nextGate t i).bind (fun u => follow u is)

def address (n : Nat) : List Nat → Nat
  | [] => 0
  | i :: is => i + (n+2) * address n is

def digits (n : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, p => (p % (n+2)) :: digits n k (p / (n+2))

def inspect (t : Tree) (q : Field) (n k p : Nat) : Nat :=
  match follow t (digits n k p) with
  | some g => label g q
  | none => 0

theorem exists_gate (t : Tree) (n k p : Nat) :
    inspect t .kind n k p ≠ 0 ↔ ∃ g, follow t (digits n k p) = some g := by
  unfold inspect
  cases follow t (digits n k p) with
  | none => simp
  | some g => cases g <;> simp [label] <;> split <;> decide

variable {n k d p i : Nat} {t g : Tree} {xs : List Nat}

theorem follow_shape (ht : t.within d n) (h : follow t xs = some g) :
    xs.length ≤ d ∧ (∀ i ∈ xs, i < n+2) ∧ g.within (d-xs.length) n := by
  induction xs generalizing t d with
  | nil =>
    simp only [follow,Option.some.injEq] at h
    subst g
    simp [ht]
  | cons i is ih =>
    obtain ⟨u,a,b⟩ : ∃ u, nextGate t i = some u ∧ follow u is = some g := by
      rw [follow] at h
      cases e : nextGate t i with
      | none => simp [e] at h
      | some u => exact ⟨_,rfl,by simpa [e] using h⟩
    have ok : 0 < d ∧ i < n+2 ∧ u.within (d-1) n := by
      cases t with
      | const | input => simp [nextGate] at a
      | pair op l r =>
        rw [Tree.within] at ht
        simp only [nextGate] at a
        split at a
        · split at a <;> cases a <;> exact ⟨ht.1,by omega,by first | exact ht.2.1 | exact ht.2.2⟩
        · cases a
      | fan par m f =>
        rw [Tree.within] at ht
        simp only [nextGate] at a
        split at a
        · cases a
          exact ⟨ht.1,by omega,ht.2.2 _ (by assumption)⟩
        · cases a
    obtain ⟨len,mem,tail⟩ := ih ok.2.2 b
    rw [List.length_cons]
    refine ⟨by omega,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|h'
      · exact ok.2.1
      · exact mem _ h'
    · rw [show d - (is.length + 1) = d-1-is.length by omega]
      exact tail

theorem address_lt (ok : ∀ i ∈ xs, i < n+2) : address n xs < (n+2)^xs.length := by
  induction xs with
  | nil => simp [address]
  | cons i is ih =>
    have a := ok i (by simp)
    have b := ih (fun j hj => ok j (by simp [hj]))
    have m := Nat.mul_le_mul_left (n+2) b
    rw [Nat.mul_succ] at m
    rw [address,List.length_cons,Nat.pow_succ,Nat.mul_comm _ (n+2)]
    omega

theorem digits_address (ok : ∀ i ∈ xs, i < n+2) :
    digits n xs.length (address n xs) = xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    have a := ok i (by simp)
    rw [List.length_cons,address,digits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt a,Nat.zero_add,
      ih (fun j hj => ok j (by simp [hj]))]

theorem address_digits (hp : p < (n+2)^k) :
    (digits n k p).length = k ∧ address n (digits n k p) = p := by
  induction k generalizing p with
  | zero =>
    simp only [Nat.pow_zero] at hp
    simp [digits,address,show p=0 by omega]
  | succ k ih =>
    rw [Nat.pow_succ] at hp
    obtain ⟨x,y⟩ := ih ((Nat.div_lt_iff_lt_mul (by omega : 0 < n + 2)).mpr hp)
    rw [digits,List.length_cons,x,address,y,Nat.mod_add_div]
    exact ⟨rfl,rfl⟩

theorem address_child (xs : List Nat) (n i : Nat) :
    address n (xs ++ [i]) = address n xs + (n+2)^xs.length * i := by
  induction xs with
  | nil => simp [address]
  | cons j js ih =>
    rw [List.cons_append,address,ih,address,List.length_cons,Nat.pow_succ,
      Nat.mul_comm _ (n+2),Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]

theorem follow_child (xs : List Nat) (t : Tree) (i : Nat) :
    follow t (xs ++ [i]) = (follow t xs).bind (fun u => nextGate u i) := by
  induction xs generalizing t with
  | nil => simp [follow]
  | cons j js ih =>
    rw [List.cons_append,follow,follow]
    cases nextGate t j <;> simp [ih]

theorem inspect_path (q : Field) (ht : t.within d n) (h : follow t xs = some g) :
    xs.length ≤ d ∧ address n xs < (n+2)^xs.length ∧
    inspect t q n xs.length (address n xs) = label g q := by
  obtain ⟨l,ok,_⟩ := follow_shape ht h
  exact ⟨l,address_lt ok,by simp [inspect,digits_address ok,h]⟩

theorem child_exists (g : Tree) (i : Nat) :
    i < label g .arity ↔ ∃ child, nextGate g i = some child := by
  cases g <;> simp [label,nextGate]
  all_goals split <;> simp_all

/-- Read the i-th incoming wire by appending its child number. -/
theorem wire_at (ht : t.within d n) (hp : p < (n+2)^k)
    (h : follow t (digits n k p) = some g) (hi : i < label g .arity) :
    k+1 ≤ d ∧ p + (n+2)^k * i < (n+2)^(k+1) ∧
    follow t (digits n (k+1) (p + (n+2)^k * i)) = nextGate g i := by
  obtain ⟨c,hc⟩ := (child_exists g i).mp hi
  have w : follow t (digits n k p ++ [i]) = some c := by rw [follow_child,h]; exact hc
  obtain ⟨le,ok,_⟩ := follow_shape ht w
  have eq := digits_address ok
  have lt := address_lt ok
  obtain ⟨u,v⟩ := address_digits hp
  simp only [List.length_append,List.length_singleton,u,address_child,v] at le eq lt
  exact ⟨le,lt,by rw [eq,w,hc]⟩

end FirstBatch.Circuits
