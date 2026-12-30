import FirstBatch.II.Finite
import Mathlib.Data.Finite.Sigma

/-! # Regularity of fixed-length letter codes with a short constant suffix. -/

namespace FirstBatch.II
variable {A B S : Type} {d : ℕ}

theorem State.room (n : ℕ) : ∃ T : Type, State T ∧ n+1 ≤ Nat.card T := by
  induction n with
  | zero => exact ⟨Bool,.bool,by simp⟩
  | succ n ih =>
    obtain ⟨T,h,g⟩ := ih
    refine ⟨Bool × T,.prod .bool h,?_⟩
    rw [Nat.card_prod,card_bool]
    omega

theorem Reg.ofFinite {P : Lang A} [Finite S] (e : List A → S) (hg : Stable e)
    (hp : ∀ u v, e u = e v → (P u ↔ P v)) : Reg P := by
  classical
  obtain ⟨T,ht,h⟩ := State.room (Nat.card S)
  haveI := ht.finite
  letI := Fintype.ofFinite T
  letI := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := T) (by omega)
  exact ⟨T,ht,f ∘ e,fun a _ _ he => congrArg f (hg a _ _ (f.injective he)),
    fun _ _ he => hp _ _ (f.injective he)⟩

abbrev Short (B : Type) (d : ℕ) := { v : List B // v.length ≤ d }

instance shortFinite [Finite B] : Finite (Short B d) := by
  let f : ((i : Fin (d+1)) × Word B i.val) → Short B d :=
    fun z => ⟨z.2.val,by rw [z.2.2]; exact Nat.le_of_lt_succ z.1.isLt⟩
  exact Finite.of_surjective f (fun x => ⟨⟨⟨x.val.length,Nat.lt_succ_of_le x.2⟩,x.val,rfl⟩,rfl⟩)

def encode (C : A → Word B d) (w : List A) : List B := w.flatMap fun a => (C a).val

theorem encode_length (C : A → Word B d) (w : List A) :
    (encode C w).length = w.length * d := by
  induction w with
  | nil => simp [encode]
  | cons a w ih =>
    change ((C a).val ++ encode C w).length = _
    rw [List.length_append,(C a).property,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem encode_inj (hd : 0 < d) {C : A → Word B d} (h : Function.Injective C) :
    Function.Injective (encode C) := by
  intro x
  induction x with
  | nil =>
    intro y e
    have g := congrArg List.length e
    rw [encode_length,encode_length,List.length_nil,zero_mul] at g
    have := (Nat.mul_eq_zero.mp g.symm).resolve_right hd.ne'
    exact (List.eq_nil_of_length_eq_zero this).symm
  | cons a x ih =>
    intro y e
    cases y with
    | nil =>
      have g := congrArg List.length e
      rw [encode_length,encode_length,List.length_nil,zero_mul] at g
      exact False.elim ((Nat.mul_pos (Nat.succ_pos x.length) hd).ne' g)
    | cons b y =>
      change (C a).val ++ encode C x = (C b).val ++ encode C y at e
      obtain ⟨e,f⟩ := List.append_inj e ((C a).2.trans (C b).2.symm)
      rw [h (Subtype.ext e),ih f]

def coded (C : A → Word B d) (P : Lang A) (w : List B) :=
  ∃ x, w = encode C x ∧ P x

def buffers (C : A → Word B d) (e : List A → S)
    (w : List B) (p : Short B d) (q : S) :=
  ∃ x, w = p.val ++ encode C x ∧ e x = q

private theorem buffer_step (C : A → Word B d) (hd : 0 < d)
    {e : List A → S} (hg : Stable e) {u v : List B}
    (g : buffers C e u = buffers C e v) (b : B) (p : Short B d) (q : S) :
    buffers C e (b::u) p q → buffers C e (b::v) p q := by
  rintro ⟨x,h,rfl⟩
  rcases p with ⟨_ | ⟨c,p⟩,hp⟩
  · change b::u = encode C x at h
    cases x with
    | nil => cases h
    | cons a x =>
      change b::u = (C a).val ++ encode C x at h
      have len := (C a).2
      cases he : (C a).val with
      | nil => rw [he,List.length_nil] at len; omega
      | cons c t =>
        rw [he] at h
        obtain ⟨rfl,hu⟩ := List.cons.inj h
        rw [he,List.length_cons] at len
        let z : Short B d := ⟨t,by omega⟩
        have hx : buffers C e u z (e x) := ⟨x,hu,rfl⟩
        rw [g] at hx
        obtain ⟨y,hy,ey⟩ := hx
        refine ⟨a::y,?_,hg _ _ _ ey⟩
        change b::v = (C a).val ++ encode C y
        rw [he,hy]
        rfl
  · change b::u = c::(p ++ encode C x) at h
    obtain ⟨rfl,hu⟩ := List.cons.inj h
    let z : Short B d := ⟨p,by simp only [List.length_cons] at hp; omega⟩
    have hx : buffers C e u z (e x) := ⟨x,hu,rfl⟩
    rw [g] at hx
    obtain ⟨y,hy,ey⟩ := hx
    exact ⟨y,congrArg (List.cons b) hy,ey⟩

theorem Reg.encodeLang [Finite B] {P : Lang A} (h : Reg P) (C : A → Word B d)
    (hd : 0 < d) : Reg (coded C P) := by
  obtain ⟨S,hs,e,hg,hp⟩ := h
  haveI := hs.finite
  have acc : ∀ u v, buffers C e u = buffers C e v → coded C P u → coded C P v := by
    rintro u v g ⟨x,hx,a⟩
    have hx' : buffers C e u ⟨[],Nat.zero_le d⟩ (e x) := ⟨x,hx,rfl⟩
    rw [g] at hx'
    obtain ⟨y,hy,ey⟩ := hx'
    exact ⟨y,hy,(hp _ _ ey).mpr a⟩
  apply Reg.ofFinite (buffers C e)
  · intro b u v g
    exact funext fun p => funext fun q => propext
      ⟨buffer_step C hd hg g b p q,buffer_step C hd hg g.symm b p q⟩
  · exact fun u v g => ⟨acc u v g,acc v u g.symm⟩

def padding (d : ℕ) (b : B) (w : List B) := ∃ r < d, w = List.replicate r b

theorem padding_reg (d : ℕ) (b : B) : Reg (padding d b) := by
  induction d with
  | zero => exact (Reg.fixed False).congr (fun w => by simp [padding])
  | succ d ih =>
    apply (Reg.nil.union (ih.first (fun a => a = b))).congr
    intro w
    constructor
    · rintro (rfl | ⟨a,y,rfl,rfl,r,hr,rfl⟩)
      · exact ⟨0,Nat.succ_pos _,rfl⟩
      · exact ⟨r+1,by omega,List.replicate_succ.symm⟩
    · rintro ⟨(_ | r),hr,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b,List.replicate r b,List.replicate_succ,rfl,r,by omega,rfl⟩

end FirstBatch.II
