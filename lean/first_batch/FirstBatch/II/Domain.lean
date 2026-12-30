import FirstBatch.II.Exact

/-!
# Proposition 5(1), disclosure of the legal domain

The decoder is allowed to compute with a set of queries, without receiving
the answer table. Any fixed choice function on nonempty domains suffices.
-/

namespace FirstBatch.II
variable {X Y I : Type} {n : ℕ}

def domain (F : Task X Y) (x : X) : Y → Prop := fun y => ∃ b, F x y b

def disclosed (F : Task X Y) : Task X ((Y → Prop) × Y) :=
  fun x z b => z.1 = domain F x ∧ F x z.2 b

def Hybrid (F : Task X Y) (mix : Y → Y → Y → Prop) :=
  ∀ x y z b c, F x y b → F x z c →
    ((∃ w, mix y z w ∧ domain F x w) ↔ b = c)

theorem Hybrid.one {F : Task X Y} {mix : Y → Y → Y → Prop} (h : Hybrid F mix) :
    Deterministic (disclosed F) 1 := by
  classical
  let send := fun x : X =>
    if g : ∃ y, domain F x y then Classical.choose (Classical.choose_spec g) else false
  let decode := fun (D : Y → Prop) (y : Y) (a : Bool) =>
    if g : ∃ z, D z then
      if ∃ w, mix (Classical.choose g) y w ∧ D w then a else !a
    else false
  refine ⟨fun x _ => send x,fun m z => decode z.1 z.2 (m ⟨0,by decide⟩),?_⟩
  rintro x ⟨D,y⟩ b ⟨e,hb⟩
  change D = domain F x at e
  subst D
  have g : ∃ z, domain F x z := ⟨y,b,hb⟩
  let z := Classical.choose g
  let a := Classical.choose (Classical.choose_spec g)
  have ha : F x z a := Classical.choose_spec (Classical.choose_spec g)
  change decode (domain F x) y (send x) = b
  simp only [decode,send,dif_pos g]
  change (if ∃ w, mix z y w ∧ domain F x w then a else !a) = b
  rw [h _ _ _ _ _ ha hb]
  cases a <;> cases b <;> simp

def layouts (L : I → Layer X Y) := fun i => (L i).chart

/-- Use the first component of y and the second of z. Only paths and
the common shape matter. No part of Alice's input occurs in this test. -/
def splice (L : I → Layer X Y) (y z w : Word Y n) :=
  ∃ i p s, (L i).right y.val ∧ (L i).right z.val ∧ (L i).right w.val ∧
    (L i).pm y.val (some p) ∧ (L i).sm z.val s ∧
    (L i).pm w.val (some p) ∧ (L i).sm w.val s

theorem splice_correct {L : I → Layer X Y} (hs : Separated (layouts L)) :
    Hybrid (wordTask (layouts L) n) (splice L) := by
  rintro x y z b c ⟨i,hy⟩ ⟨j,hz⟩
  have he := hs.1 _ _ _ hy.1.1 hz.1.1
  subst j
  obtain ⟨⟨hx,ry⟩,⟨p,hp,mp⟩,_⟩ := ((L i).live_iff).mp hy
  obtain ⟨⟨_,rz⟩,_,s,hsp,ms⟩ := ((L i).live_iff).mp hz
  constructor
  · rintro ⟨w,⟨j,q,t,hy',_,_,hq,ht,hqw,htw⟩,d,k,hw⟩
    have ij := hs.2 i j _ ry hy'
    subst j
    have ik := hs.1 i k _ hx hw.1.1
    subst k
    obtain ⟨_,⟨q',hq',mq⟩,t',ht',mt⟩ := ((L i).live_iff).mp hw
    have ep : p = q := Option.some.inj ((L i).pu _ _ _ hp hq)
    have es : s = t := (L i).su _ _ _ hsp ht
    subst q
    subst t
    have eq : p = q' := Option.some.inj ((L i).pu _ _ _ hqw hq')
    have er : s = t' := (L i).su _ _ _ htw ht'
    subst q'
    subst t'
    exact (mp.unique mq).trans (mt.unique ms)
  · intro e
    subst c
    obtain ⟨w,rw,hpw,hsw⟩ := (L i).ontoR (some p) s
    have l : w.length = n := ((L i).lenR _ rw).trans
      (((L i).lenR _ ry).symm.trans y.property)
    exact ⟨⟨w,l⟩,⟨i,p,s,ry,rz,rw,hp,hsp,hpw,hsw⟩,b,i,
      ((L i).live_iff).mpr ⟨⟨hx,rw⟩,⟨p,hpw,mp⟩,s,hsw,ms⟩⟩

theorem Pattern.disclosed_L (A : Pattern) (n : ℕ) :
    Deterministic (disclosed (A.L.task n)) 1 :=
  (splice_correct (L := Blocks.build (fun i => (A.F i).blockL)) A.L.sep).one

theorem Pattern.disclosed_R (A : Pattern) (n : ℕ) :
    Deterministic (disclosed (A.R.task n)) 1 :=
  (splice_correct (L := Blocks.build (fun i => (A.F i).blockR)) A.R.sep).one

/-- Constant colorings of a common shape have exactly the same domain. -/
theorem Pattern.opposite (A : Pattern) (hn : 0 < n) :
    ∃ x x', Conflict (disclosed (A.task n)) x x' := by
  obtain ⟨i,hi⟩ := A.every n hn
  let p := (A.F i).net.pack ⟨0,(A.F i).net.pos⟩
  obtain ⟨y,hy,hp⟩ := (A.F i).ontoR p
  let w : Word A.Y n := ⟨y,((A.F i).lenR _ hy).trans hi⟩
  let P := fun q : Word A.Y n => (A.F i).right q.val ∧ ∃ t, (A.F i).trace q.val t
  have const : ∀ b : Bool, ∃ x, domain (A.task n) x = P ∧ A.task n x w b := by
    intro b
    obtain ⟨x,hx,h⟩ := (A.F i).all_colors b
    let z : Word A.X n := ⟨x,((A.F i).lenL _ hx).trans hi⟩
    refine ⟨z,?_,i,(h y).mpr ⟨hy,p,hp⟩⟩
    funext q
    apply propext
    constructor
    · rintro ⟨c,j,g⟩
      have he := A.sep.1 i j x hx g.1.1
      subst j
      obtain ⟨⟨_,r⟩,t,ht,_⟩ := g
      exact ⟨r,t,ht⟩
    · exact fun a => ⟨b,i,(h _).mpr a⟩
  obtain ⟨x,hx,gx⟩ := const false
  obtain ⟨x',hx',gx'⟩ := const true
  exact ⟨x,x',(P,w),false,true,⟨hx.symm,gx⟩,⟨hx'.symm,gx'⟩,by decide⟩

theorem Expr.disclosed_exact {a : Expr} (h : a ≠ .B) (n : ℕ) :
    Deterministic (disclosed (a.compile.task n)) 1 := by
  cases a with
  | B => exact False.elim (h rfl)
  | L a => exact a.compile.disclosed_L n
  | R a => exact a.compile.disclosed_R n

end FirstBatch.II
