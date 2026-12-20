import Std
/- C11: principal-ideal rank drops bound erasures for a hybrid
   left context of true values and right context of surviving values.
   No assumptions about the randomized encoding or the input parsing. -/
namespace Hybrid
set_option maxHeartbeats 1200000

variable {H : Type}

structure Cell (H : Type) where
  actual : H
  guess : H
  lost : H → H → Bool

variable (op : H → H → H)
def pref (p : H) : List (Cell H) → H
  | [] => p
  | x::xs => pref (op p x.actual) xs

def suff (q : H) : List (Cell H) → H
  | [] => q
  | x::xs => op x.guess (suff q xs)

def cost (p q : H) : List (Cell H) → Nat
  | [] => 0
  | x::xs => (if x.lost p q then 1 else 0) + cost p q xs

theorem cost_cat (p q : H) (xs ys : List (Cell H)) :
    cost p q (xs ++ ys) = cost p q xs + cost p q ys := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

theorem pref_cat (p : H) (xs ys : List (Cell H)) :
    pref op p (xs ++ ys) = pref op (pref op p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Reaching a later prefix (or a longer suffix with the opposite
    multiplication) by successively multiplying on one side. -/
inductive Cone (op : H → H → H) (a : H) : H → Prop where
 | here : Cone op a a
 | step {b : H} (h : Cone op a b) (c : H) : Cone op a (op b c)

theorem extend {a b : H} (h : Cone op a b) (xs : List (Cell H)) :
    Cone op a (pref op b xs) := by
  induction xs generalizing b with
  | nil => exact h
  | cons x xs ih => exact ih (Cone.step h x.actual)

theorem cat_cone {a b c : H} (h : Cone op a b) (k : Cone op b c) :
    Cone op a c := by
  induction k with
  | here => exact h
  | step _ t ih => exact .step ih t

structure Drop (op : H → H → H) (R S : H → Nat)
    (x : Cell H) : Prop where
  right : ∀ a p q, Cone op (op a x.actual) p →
    R (op a x.actual) + (if x.lost p q then 1 else 0) ≤ R a
  left : ∀ b p q, Cone (fun u v => op v u) (op x.guess b) q →
    S (op x.guess b) + (if x.lost p q then 1 else 0) ≤ S b

variable {op} {R S : H → Nat}

theorem bound_before (xs : List (Cell H)) (h : ∀ x ∈ xs, Drop op R S x)
    (a p q : H) (k : Cone op (pref op a xs) p) :
    cost p q xs + R (pref op a xs) ≤ R a := by
  induction xs generalizing a with
  | nil => simp [cost,pref]
  | cons x xs ih =>
    have hx := h x (.head _)
    have h1 := ih (fun z hz => h z (.tail _ hz)) (op a x.actual) k
    have h2 := hx.right a p q (cat_cone op (extend op (.here) xs) k)
    simp only [cost,pref]
    omega

theorem bound_after (xs : List (Cell H)) (h : ∀ x ∈ xs, Drop op R S x)
    (b p q : H) (k : Cone (fun u v => op v u) (suff op b xs) q) :
    cost p q xs + S (suff op b xs) ≤ S b := by
  induction xs with
  | nil => simp [cost,suff]
  | cons x xs ih =>
    have hx := h x (.head _)
    have h1 := ih (fun z hz => h z (.tail _ hz))
      (cat_cone (fun u v => op v u) (Cone.step (.here) x.guess) k)
    have h2 := hx.left (suff op b xs) p q k
    simp only [cost,suff]
    omega

/-- If each surviving value respects the negative tests and all
    repaired rows, the entire sandwiched product agrees. -/
theorem telescope (xs : List (Cell H)) (a b : H)
    (assoc : ∀ i j k, op (op i j) k = op i (op j k))
    (drops : ∀ x ∈ xs, Drop op R S x)
    (repaired : ∀ x ∈ xs, ∀ p q, cost p q xs ≤ R a + S b + 1 →
      op (op p x.actual) q = op (op p x.guess) q) :
    op (pref op a xs) b = op a (suff op b xs) := by
  suffices ∀ rest before : List (Cell H), xs = before ++ rest →
      op (pref op a xs) b = op (pref op a before) (suff op b rest) by
    exact this xs [] rfl
  intro rest
  induction rest with
  | nil =>
    intro before e
    rw [e,List.append_nil]
    rfl
  | cons x rest ih =>
    intro before e
    let p := pref op a before
    let q := suff op b rest
    have hb : ∀ y ∈ before, Drop op R S y := by
      intro y hy
      apply drops y
      rw [e]
      exact List.mem_append_left _ hy
    have hr : ∀ y ∈ rest, Drop op R S y := by
      intro y hy
      apply drops y
      rw [e]
      exact List.mem_append_right _ (.tail _ hy)
    have h1 := bound_before before hb a p q (.here)
    have h2 := bound_after rest hr b p q (.here)
    have h3 : cost p q xs ≤ R a + S b + 1 := by
      rw [e,cost_cat,cost]
      split <;> omega
    have hx : x ∈ xs := by
      rw [e]
      exact List.mem_append_right _ (.head _)
    have k := ih (before ++ [x]) (by simpa using e)
    rw [pref_cat] at k
    change op (pref op a xs) b = op (op p x.actual) q at k
    exact k.trans ((repaired x hx p q h3).trans (assoc p x.guess q))

#print axioms telescope
end Hybrid
