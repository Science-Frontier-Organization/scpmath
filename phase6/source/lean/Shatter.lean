import Std

/- A finite weighted form of the shattering lemma, and the one-sided
   reconstruction step. No choice of a common extension is assumed. -/
namespace Phase6B.Shatter
open Classical

def Word (A : Type) : Nat → Type
  | 0 => Unit
  | n+1 => A × Word A n

variable {A : Type}

def valid (alphabet : List A) : (n : Nat) → Word A n → Prop
  | 0, _ => True
  | n+1, x => x.1 ∈ alphabet ∧ valid alphabet n x.2

def agree : (n : Nat) → Word Bool n → Word A n → Word A n → Prop
  | 0, _, _, _ => True
  | n+1, mask, x, y => (mask.1 = true → x.1 = y.1) ∧ agree n mask.2 x.2 y.2

def shat (alphabet : List A) (n : Nat) (F : Word A n → Prop)
    (s : Word Bool n) : Prop :=
  ∀ y, valid alphabet n y → ∃ x, valid alphabet n x ∧ F x ∧ agree n s x y

def joinF (alphabet : List A) (n : Nat) (F : Word A (n+1) → Prop) (x : Word A n) :=
  ∃ a ∈ alphabet, F (a,x)

def meetF (alphabet : List A) (n : Nat) (F : Word A (n+1) → Prop) (x : Word A n) :=
  ∀ a ∈ alphabet, F (a,x)

theorem ignore_head {L : List A} {n : Nat} {F : Word A (n+1) → Prop} {s : Word Bool n}
    (h : shat L n (joinF L n F) s) :
    shat L (n+1) F (false,s) := by
  intro y hy
  obtain ⟨x,hx,⟨a,ha,hf⟩,he⟩ := h y.2 hy.2
  exact ⟨(a,x),⟨ha,hx⟩,hf,by simp [agree, he]⟩

theorem keep_head {L : List A} {n : Nat} {F : Word A (n+1) → Prop} {s : Word Bool n}
    (h : shat L n (meetF L n F) s) :
    shat L (n+1) F (true,s) := by
  intro y hy
  obtain ⟨x,hx,hf,he⟩ := h y.2 hy.2
  exact ⟨(y.1,x),⟨hy.1,hx⟩,hf y.1 hy.1,by simp [agree, he]⟩

noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit,hp,h hp]
  · simp [bit,hp]

def total (L : List A) : (n : Nat) → (Word A n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => total L n (fun x => (L.map (fun a => f (a,x))).sum)

noncomputable def card (L : List A) (n : Nat) (F : Word A n → Prop) : Nat :=
  total L n (fun x => bit (F x))

theorem sum_mono {L : List A} {f g : A → Nat} (h : ∀ a, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simpa using Nat.add_le_add (h a) ih

theorem total_mono {L : List A} {n : Nat} {f g : Word A n → Nat} (h : ∀ x, f x ≤ g x) :
    total L n f ≤ total L n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    simp only [total]
    apply ih
    intro x
    exact sum_mono (fun a => h (a,x))

theorem sum_linear (L : List A) (f g : A → Nat) (r : Nat) :
    (L.map (fun a => r*f a + g a)).sum = r*(L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    omega

theorem total_linear (L : List A) (n : Nat) (f g : Word A n → Nat) (r : Nat) :
    total L n (fun x => r*f x + g x) = r*total L n f + total L n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    have e : (fun x : Word A n => (L.map (fun a => r*f (a,x) + g (a,x))).sum) =
        (fun x => r*(L.map (fun a => f (a,x))).sum + (L.map (fun a => g (a,x))).sum) :=
      funext (fun x => sum_linear L (fun a => f (a,x)) (fun a => g (a,x)) r)
    rw [e]
    exact ih _ _

theorem support_count (L : List A) (p : A → Prop) :
    (L.map (fun a => bit (p a))).sum ≤ L.length ∧
    ((L.map (fun a => bit (p a))).sum = L.length → ∀ a ∈ L, p a) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    by_cases ha : p a
    · simp only [bit, if_pos ha] at *
      constructor
      · omega
      · intro hh b hb
        rcases List.mem_cons.mp hb with e|e
        · exact e ▸ ha
        · exact ih.2 (by omega) b e
    · simp only [bit, if_neg ha] at *
      constructor
      · omega
      · intro hh
        omega

theorem one_fibre (L : List A) (p : A → Prop) :
    (L.map (fun a => bit (p a))).sum ≤
    (L.length-1)*bit (∃ a ∈ L, p a) + bit (∀ a ∈ L, p a) := by
  obtain ⟨h1,h2⟩ := support_count L p
  by_cases hs : ∃ a ∈ L, p a
  · by_cases hf : ∀ a ∈ L, p a
    · have hh : bit (∃ a ∈ L, p a) = 1 := if_pos hs
      have hi : bit (∀ a ∈ L, p a) = 1 := if_pos hf
      rw [hh,hi,Nat.mul_one]
      omega
    · have ne : (L.map (fun a => bit (p a))).sum ≠ L.length := fun he => hf (h2 he)
      have h : bit (∃ a ∈ L, p a) = 1 := by simp [bit,hs]
      rw [h, Nat.mul_one]
      omega
  · have e : (L.map (fun a => bit (p a))).sum = 0 := by
      have eq : L.map (fun a => bit (p a)) = L.map (fun _ => 0) := by
        apply List.map_congr_left
        intro a ha
        simp [bit,show ¬ p a from fun h => hs ⟨a,ha,h⟩]
      rw [eq]
      clear hs eq h1 h2
      induction L with
      | nil => simp
      | cons _ t ih => simp [ih]
    rw [e]
    exact Nat.zero_le _

theorem split_card (L : List A) (n : Nat) (F : Word A (n+1) → Prop) :
    card L (n+1) F ≤ (L.length-1)*card L n (joinF L n F) + card L n (meetF L n F) := by
  unfold card
  rw [total, ← total_linear]
  apply total_mono
  intro x
  exact one_fibre L (fun a => F (a,x))

/- Weight of S equals (K-1)^(n-|S|), accumulated over masks.
   With a duplicate-free L this divided by K^n is the product probability. -/
noncomputable def mass (r : Nat) : (n : Nat) → (Word Bool n → Prop) → Nat
  | 0, G => bit (G ())
  | n+1, G => r*mass r n (fun s => G (false,s)) + mass r n (fun s => G (true,s))

theorem mass_mono {r n : Nat} {G H : Word Bool n → Prop} (h : ∀ s, G s → H s) :
    mass r n G ≤ mass r n H := by
  induction n with
  | zero => exact bit_mono (h ())
  | succ n ih =>
    simp only [mass]
    exact Nat.add_le_add (Nat.mul_le_mul_left r (ih (fun s => h (false,s))))
      (ih (fun s => h (true,s)))

theorem all_mass (r n : Nat) :
    mass r n (fun _ => True) = (r+1)^n := by
  induction n with
  | zero => simp [mass,bit]
  | succ n ih => simp [mass,ih,Nat.pow_succ,Nat.mul_add,Nat.mul_comm, Nat.add_mul]

theorem weighted (L : List A) (n : Nat) (F : Word A n → Prop) :
    card L n F ≤ mass (L.length-1) n (shat L n F) := by
  induction n with
  | zero =>
    apply bit_mono
    intro h y _
    exact ⟨(),trivial,h,trivial⟩
  | succ n ih =>
    apply Nat.le_trans (split_card L n F)
    rw [mass]
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      exact Nat.le_trans (ih _) (mass_mono (fun _ h => ignore_head h))
    · exact Nat.le_trans (ih _) (mass_mono (fun _ h => keep_head h))

theorem one_sided (L : List A) (n : Nat) (F : Word A n → Prop)
    (bad : Word Bool n → Prop) (small : ∀ s, shat L n F s → bad s) :
    card L n F ≤ mass (L.length-1) n bad :=
  Nat.le_trans (weighted L n F) (mass_mono small)

theorem recover {L : List A} {n : Nat} {F : Word A n → Prop} {s : Word Bool n}
    {Input : Type} (sample : Word A n → Input) (acc : Input → Prop)
    (h : shat L n F s) (yes : ∀ x, F x → acc (sample x))
    (y : Word A n) (validY : valid L n y) (z : Input)
    (dominates : ∀ x, valid L n x → agree n s x y → acc (sample x) → acc z) :
    acc z := by
  obtain ⟨x,hx,hf,he⟩ := h y validY
  exact dominates x hx he (yes x hf)

#print axioms weighted
#print axioms one_sided
#print axioms recover
#print axioms all_mass
end Phase6B.Shatter
