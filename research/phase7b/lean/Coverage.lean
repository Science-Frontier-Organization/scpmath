import Cache

/- A function-independent transfer of one-sided coverage bounds.
   The records are counted by Pascal recursion. No distributional assumptions on paths. -/
namespace Phase7B
open Classical Phase6B.Frequency Phase6B.Eight Phase6B.Segments Phase6B.Semantic
open Phase6B.Triangle Phase6B.Volume
noncomputable section
variable {I Q : Type}

def Eligible (G : Graph I Q) (k : Nat) (xs : List I) (x : Word I) :=
  ∃ t, Reads G x G.start t G.finish ∧ cost t ≤ k ∧ repeated t ⊆ xs

def Covers (F : Word I → Prop) (X : List (Word I)) (S z : Nat) : Prop :=
  ∀ (Q : Type) (G : Graph I Q), Reliable G F →
   ∀ qs : List Q, (∀ q, q∈qs) → qs.length ≤ S →
     z * (select X (NoRepeat G)).length ≤ X.length

theorem branching {i : I} {xs : List I} {k : Nat} {G : Graph I Q} {x : Word I}
    (h : Eligible G (k+1) (i::xs) x) :
    Eligible G (k+1) xs x ∨
    Eligible (cache G i false) k xs x ∨ Eligible (cache G i true) k xs x := by
  obtain ⟨t,r,b,s⟩ := h
  by_cases hi : i∈repeated t
  · have good : Eligible (cache G i (x i)) k xs x := by
      refine ⟨firstOnly i t,validated r,?_,?_⟩
      · have := save_bit i t hi
        omega
      · intro j hj
        have a := remain _ _ _ hj
        exact (List.mem_cons.mp (s a.2)).resolve_left a.1
    cases e : x i
    · rw [e] at good; exact .inr (.inl good)
    · rw [e] at good; exact .inr (.inr good)
  · refine .inl ⟨t,r,b,?_⟩
    intro j hj
    exact (List.mem_cons.mp (s hj)).resolve_left (fun e => hi (e ▸ hj))

theorem select_le {A : Type} {X : List A} {p q : A → Prop}
    (nd : X.Nodup) (h : ∀ a, p a → q a) :
    (select X p).length ≤ (select X q).length := by
  apply list_bound (sel_nd nd p)
  intro a ha
  obtain ⟨b,c⟩ := sel_mem.mp ha
  exact sel_mem.mpr ⟨b,h a c⟩

theorem tri_le {A : Type} {X : List A} {r p q s : A → Prop}
    (nd : X.Nodup) (h : ∀ a, r a → p a ∨ q a ∨ s a) :
    (select X r).length ≤ (select X p).length + (select X q).length + (select X s).length := by
  rw [← List.length_append,← List.length_append]
  apply list_bound (sel_nd nd r)
  intro a ha
  obtain ⟨b,c⟩ := sel_mem.mp ha
  simp only [List.mem_append,sel_mem,b,true_and]
  exact or_assoc.mpr (h a c)

theorem ball_pos (n k) : 1 ≤ volume n k := by
  induction k with
  | zero => rw [vol_zero]; exact Nat.le_refl _
  | succ k ih => rw [accum]; omega

variable {F : Word I → Prop} {X : List (Word I)} {S z : Nat}

theorem records (nd : X.Nodup) (cv : Covers F X S z)
    (xs : List I) (k : Nat) (G : Graph I Q) (ok : Reliable G F)
    (qs : List Q) (all : ∀ q, q∈qs) (size : qs.length + k ≤ S) :
    z * (select X (Eligible G k xs)).length ≤ volume xs.length k * 2^k * X.length := by
  induction xs generalizing k Q with
  | nil =>
    have de : ∀ x, Eligible G k [] x → NoRepeat G x := by
      rintro x ⟨t,r,_,s⟩
      have e : repeated t = [] := by
        cases a : repeated t with
        | nil => rfl
        | cons i u => exact False.elim (List.not_mem_nil (s (show i∈repeated t by rw [a]; simp)))
      exact ⟨t,r,(zero_cost t).mp (by rw [cost,e]; rfl)⟩
    have ub := Nat.le_trans (Nat.mul_le_mul_left z (select_le nd de))
      (cv _ G ok qs all (by omega))
    exact Nat.le_trans ub (Nat.le_mul_of_pos_left _ (Nat.mul_pos (ball_pos ..) (Nat.two_pow_pos _)))
  | cons i xs ih =>
    cases k with
    | zero =>
      have de : ∀ x, Eligible G 0 (i::xs) x → NoRepeat G x :=
        fun _ ⟨t,r,b,_⟩ => ⟨t,r,(zero_cost t).mp (by omega)⟩
      rw [vol_zero,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left z (select_le nd de)) (cv _ G ok qs all (by omega))
    | succ k =>
      have skip := ih (k+1) G ok qs all size
      have take (b : Bool) := ih k (cache G i b) (cache_sound ok)
        (liftPool qs) (pool_mem all) (by rw [pool_len]; omega)
      have sum := Nat.mul_le_mul_left z (tri_le (X:=X)
        (r:=Eligible G (k+1) (i::xs)) nd (fun _ w => branching w))
      apply Nat.le_trans sum
      rw [Nat.mul_add,Nat.mul_add]
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add skip (take false)) (take true))
      rw [List.length_cons,pascal,Nat.add_mul,Nat.add_mul, Nat.pow_succ]
      rw [show volume xs.length k * (2^k * 2) * X.length =
            volume xs.length k * 2^k * X.length * 2 by ac_rfl]
      omega

theorem transfer (nd : X.Nodup) (cv : Covers F X S z)
    (xs : List I) (full : ∀ i, i∈xs) (k : Nat) (G : Graph I Q) (ok : Reliable G F)
    (qs : List Q) (all : ∀ q, q∈qs) (size : qs.length + k ≤ S) :
    z * (select X (Cheap G k)).length ≤ volume xs.length k * 2^k * X.length := by
  have a : ∀ x, Cheap G k x → Eligible G k xs x :=
    fun _ ⟨t,r,b⟩ => ⟨t,r,b,fun j _ => full j⟩
  exact Nat.le_trans (Nat.mul_le_mul_left z (select_le nd a))
    (records nd cv xs k G ok qs all size)

#print axioms transfer
end
end Phase7B
