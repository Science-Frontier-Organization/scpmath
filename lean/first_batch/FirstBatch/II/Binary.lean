import FirstBatch.II.CodeReg
import FirstBatch.II.Exact

/-!
# Binary inputs (§5.2)

Both codes use d columns. Exactly N mod d trailing zeros are allowed on
each side, so the sender and receiver never have to exchange a remainder.
-/

namespace FirstBatch.II
variable {X Y : Type} {d N : ℕ}

abbrev Code (X : Type) (d : ℕ) := X ↪ Word Bool d

theorem exists_codeword [Finite X] (h : Nat.card X ≤ 2^d) : Nonempty (Code X d) := by
  classical
  have g : Nat.card X ≤ Nat.card (Word Bool d) := by rw [card_word,card_bool]; exact h
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite (Word Bool d)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at g
  exact Function.Embedding.nonempty_of_card_le g

theorem Expr.codes (a : Expr) : let d := 3*a.depth+1
    Nonempty (Code a.compile.X d) ∧ Nonempty (Code a.compile.Y d) := by
  obtain ⟨hx,hy⟩ := a.finite
  refine ⟨exists_codeword ?_,exists_codeword a.alphabet.2⟩
  rw [a.alphabet.1]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def padded (C : Code X d) (N : ℕ) (x : Word X (N/d)) : Word Bool N :=
  ⟨encode C x.val ++ List.replicate (N%d) false,by
    rw [List.length_append,encode_length,x.property,List.length_replicate,
      Nat.mul_comm,Nat.div_add_mod]⟩

theorem padded_inj (C : Code X d) (hd : 0 < d) (N : ℕ) :
    Function.Injective (padded C N) := by
  intro x y h
  have e : encode C x.val ++ List.replicate (N%d) false =
      encode C y.val ++ List.replicate (N%d) false := congrArg Subtype.val h
  exact Subtype.ext (encode_inj hd C.injective (List.append_inj_left e
    (by rw [encode_length,encode_length,x.property,y.property])))

def bothCodes (C : Code X d) (D : Code Y d) (a : X × Y) : Word (Bool × Bool) d :=
  ⟨(C a.1).val.zip (D a.2).val,by
    rw [List.length_zip,(C _).property,(D _).property,Nat.min_self]⟩

theorem encode_both (C : Code X d) (D : Code Y d) (z : PairWord X Y) :
    encode (bothCodes C D) z = (encode C (tapeX z)).zip (encode D (tapeY z)) := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change (C a.1).val.zip (D a.2).val ++ encode (bothCodes C D) z =
      ((C a.1).val ++ encode C (tapeX z)).zip ((D a.2).val ++ encode D (tapeY z))
    rw [List.zip_append ((C _).2.trans (D _).2.symm),ih]

theorem padded_both (C : Code X d) (D : Code Y d) (x : Word X (N/d)) (y : Word Y (N/d)) :
    (padded C N x).val.zip (padded D N y).val =
    encode (bothCodes C D) (x.val.zip y.val) ++ List.replicate (N%d) (false,false) := by
  have e := x.property.trans y.property.symm
  simp only [padded,encode_both,tapeX,tapeY,List.map_fst_zip e.le,List.map_snd_zip e.ge]
  rw [List.zip_append (by rw [encode_length,encode_length,e]),List.zip_replicate,Nat.min_self]

namespace Pattern

variable (A : Pattern) (C : Code A.X d) (E : Code A.Y d)

def codedTask (N : ℕ) : Task (Word Bool N) (Word Bool N) :=
  fun x y b => ∃ u v, x = padded C N u ∧ y = padded E N v ∧ A.task (N/d) u v b

def language (b : Bool) := Cat (coded (bothCodes C E) (Answers A.F b))
  (padding d (false,false))

theorem language_reg (hd : 0 < d) (b : Bool) : Reg (A.language C E b) :=
  ((A.reg.2 b).encodeLang _ hd).cat (padding_reg _ _)

theorem language_iff (hd : 0 < d) (x y : Word Bool N) (b : Bool) :
    A.language C E b (x.val.zip y.val) ↔ A.codedTask C E N x y b := by
  constructor
  · rintro ⟨u,v,g,⟨z,rfl,hz⟩,r,hr,rfl⟩
    have len := congrArg List.length g
    rw [List.length_zip,x.property,y.property,Nat.min_self,List.length_append,
      encode_length,List.length_replicate,Nat.mul_comm] at len
    have hzlen : z.length = N/d := by
      rw [len,Nat.mul_add_div hd,Nat.div_eq_of_lt hr,add_zero]
    have rem : r = N%d := by rw [len,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
    let a : Word A.X (N/d) := ⟨tapeX z,by simp [tapeX,hzlen]⟩
    let c : Word A.Y (N/d) := ⟨tapeY z,by simp [tapeY,hzlen]⟩
    have he : a.val.zip c.val = z := (List.zip_of_prod rfl rfl).symm
    have eq : x.val.zip y.val = (padded C N a).val.zip (padded E N c).val := by
      rw [padded_both,he,← rem]; exact g
    have h₁ := congrArg (List.map Prod.fst) eq
    have h₂ := congrArg (List.map Prod.snd) eq
    have hxy := x.property.trans y.property.symm
    have hpc := (padded C N a).property.trans (padded E N c).property.symm
    rw [List.map_fst_zip hxy.le,List.map_fst_zip hpc.le] at h₁
    rw [List.map_snd_zip hxy.ge,List.map_snd_zip hpc.ge] at h₂
    exact ⟨a,c,Subtype.ext h₁,Subtype.ext h₂,(word_iff _ _ _).mp (by rw [he]; exact hz)⟩
  · rintro ⟨u,v,rfl,rfl,g⟩
    exact ⟨_,_,padded_both C E u v,⟨_,rfl,(word_iff _ _ _).mpr g⟩,_,Nat.mod_lt N hd,rfl⟩

theorem coded_functional (hd : 0 < d) (N : ℕ) : Functional (A.codedTask C E N) := by
  rintro x y b c ⟨u,v,rfl,rfl,h⟩ ⟨w,z,hw,hz,h'⟩
  cases padded_inj C hd N hw
  cases padded_inj E hd N hz
  exact A.sep.functional _ _ _ _ _ h h'

theorem coded_local (hd : 0 < d) (hN : d ≤ N) :
    SameCost (A.codedTask C E N) (A.task (N/d)) := by
  obtain ⟨i,hi⟩ := A.every _ (Nat.div_pos hN hd)
  obtain ⟨u,hu⟩ := (A.F i).exists_left
  obtain ⟨v,hv⟩ := (A.F i).exists_right
  haveI : Nonempty (Word A.X (N/d)) := ⟨⟨u,((A.F i).lenL _ hu).trans hi⟩⟩
  haveI : Nonempty (Word A.Y (N/d)) := ⟨⟨v,((A.F i).lenR _ hv).trans hi⟩⟩
  constructor
  · refine ⟨Function.invFun (padded C N),Function.invFun (padded E N),?_⟩
    rintro _ _ b ⟨x,y,rfl,rfl,h⟩
    rw [Function.leftInverse_invFun (padded_inj C hd N) x,
      Function.leftInverse_invFun (padded_inj E hd N) y]
    exact h
  · exact ⟨padded C N,padded E N,fun x y b h => ⟨x,y,rfl,rfl,h⟩⟩

theorem binary_machine (hd : 0 < d) :
    ∃ M : Machine (Bool × Bool) (Option Bool), ∀ N (x y : Word Bool N) b,
      M.eval (x.val.zip y.val) = some b ↔ A.codedTask C E N x y b := by
  classical
  obtain ⟨U,hU⟩ := (A.language_reg C E hd true).machine
  obtain ⟨V,hV⟩ := (A.language_reg C E hd false).machine
  let answer := fun p : U.Q × V.Q =>
    if U.out p.1 then some true else if V.out p.2 then some false else none
  let M : Machine (Bool × Bool) (Option Bool) :=
    ⟨U.Q × V.Q,.prod U.small V.small,(U.start,V.start),
      fun p a => (U.step p.1 a,V.step p.2 a),answer⟩
  refine ⟨M,?_⟩
  intro N x y b
  let w := x.val.zip y.val
  have eq : M.eval w = if U.eval w then some true else if V.eval w then some false else none := by
    change answer (w.foldl (fun p a => (U.step p.1 a,V.step p.2 a)) (U.start,V.start)) = _
    rw [fold_pair]
    rfl
  have u := (hU w).trans (A.language_iff C E hd x y true)
  have v := (hV w).trans (A.language_iff C E hd x y false)
  rw [eq]
  by_cases a : U.eval w
  · have h := u.mp a
    have g : ¬ A.codedTask C E N x y false :=
      fun e => (by decide : true ≠ false) (A.coded_functional C E hd N x y _ _ h e)
    cases b <;> simp [a,h,g]
  · have h := mt u.mpr a
    cases b <;> simp [a,h,v]

theorem binary_D (hd : 0 < d) (hN : d ≤ N) :
    D (A.codedTask C E N) = A.k (N/d) :=
  (A.coded_local C E hd hN).D_eq.trans (A.deterministic (Nat.div_pos hN hd))

end Pattern
end FirstBatch.II
