import FirstBatch.II.Domain

/-! # Proposition 5(2), embedding all n bits in the legality test. -/

namespace FirstBatch.II
variable {X Y I : Type} {n : ℕ}

def legality (F : Task X Y) : Task X Y :=
  fun x y b => b = true ↔ domain F x y

def rejection (F : Task X Y) : Problem X Y (Option Bool) :=
  fun x y b => match b with
    | none => ¬ domain F x y
    | some c => F x y c

theorem legality_total (F : Task X Y) (x : X) (y : Y) : ∃ b, legality F x y b := by
  by_cases h : domain F x y
  · exact ⟨true,iff_of_true rfl h⟩
  · exact ⟨false,iff_of_false (by decide) h⟩

theorem rejection_total (F : Task X Y) (x : X) (y : Y) :
    ∃ b, rejection F x y b := by
  by_cases h : domain F x y
  · obtain ⟨b,g⟩ := h
    exact ⟨some b,g⟩
  · exact ⟨none,h⟩

theorem rejection_to_legality {F : Task X Y} (x : X) (y : Y) (b : Bool)
    (h : legality F x y b) : ∃ z, rejection F x y z ∧ z.isSome = b := by
  cases b with
  | false => exact ⟨none,fun g => Bool.false_ne_true (h.mpr g),rfl⟩
  | true =>
    obtain ⟨c,hc⟩ := h.mp rfl
    exact ⟨some c,hc,rfl⟩

theorem rejection_exact {F : Task X Y} {b : ℕ} (h : Deterministic (rejection F) b) :
    Deterministic (legality F) b := by
  obtain ⟨a,d,h⟩ := h
  refine ⟨a,fun m y => (d m y).isSome,?_⟩
  intro x y b g
  obtain ⟨z,hz,rfl⟩ := rejection_to_legality _ _ _ g
  exact congrArg Option.isSome (h _ _ _ hz)

theorem rejection_unique {F : Task X Y} (h : Functional F) :
    ∀ x y a b, rejection F x y a → rejection F x y b → a = b := by
  rintro x y (_ | a) (_ | b) ha hb
  · rfl
  · exact False.elim (ha ⟨b,hb⟩)
  · exact False.elim (hb ⟨a,ha⟩)
  · exact congrArg some (h _ _ _ _ ha hb)

def Net.legalReads (N : Net) (n : ℕ) :=
  ∃ (a : Bits n → N.Paint) (q : Fin n → N.Path),
    ∀ z i, (∃ b, N.Mono (a z) (q i) b) ↔ z i = true

theorem Net.legalLeft (P S : Net) : (P.series S).legalReads P.cap := by
  let q := S.pack ⟨0,S.pos⟩
  refine ⟨fun z => Sum.elim (P.paintPack z) (fun _ => true),fun i => (P.pack i,q),?_⟩
  intro z i
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨p,s⟩ := (Net.series_mono _ _ _ _ _ _ _).mp h
    exact ((P.paintPack_correct z i).unique p).trans (s.unique (S.mono_const true q))
  · intro e
    have p := P.paintPack_correct z i
    rw [e] at p
    exact ⟨true,(Net.series_mono _ _ _ _ _ _ _).mpr ⟨p,S.mono_const true _⟩⟩

theorem Net.legalRight (P S : Net) : (P.series S).legalReads S.cap := by
  let q := P.pack ⟨0,P.pos⟩
  refine ⟨fun z => Sum.elim (fun _ => true) (S.paintPack z),fun i => (q,S.pack i),?_⟩
  intro z i
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨p,s⟩ := (Net.series_mono _ _ _ _ _ _ _).mp h
    exact ((S.paintPack_correct z i).unique s).trans (p.unique (P.mono_const true q))
  · intro e
    have s := S.paintPack_correct z i
    rw [e] at s
    exact ⟨true,(Net.series_mono _ _ _ _ _ _ _).mpr ⟨P.mono_const true _,s⟩⟩

theorem Separated.legality_hard {F : I → Chart X Y} (hs : Separated F)
    (i : I) (hi : (F i).len = n) (g : (F i).net.legalReads n) :
    Reduces (indexTask n) (legality (wordTask F n)) := by
  obtain ⟨a,q,h⟩ := g
  have left : ∀ z, ∃ x : Word X n, (F i).left x.val ∧ (F i).paint x.val = a z := by
    intro z
    obtain ⟨x,hx,e⟩ := (F i).ontoL (a z)
    exact ⟨⟨x,((F i).lenL _ hx).trans hi⟩,hx,e⟩
  have right : ∀ j, ∃ y : Word Y n, (F i).right y.val ∧ (F i).trace y.val (q j) := by
    intro j
    obtain ⟨y,hy,e⟩ := (F i).ontoR (q j)
    exact ⟨⟨y,((F i).lenR _ hy).trans hi⟩,hy,e⟩
  let f := fun z => Classical.choose (left z)
  let d := fun j => Classical.choose (right j)
  refine ⟨f,d,?_⟩
  intro z j b e
  change z j = b at e
  subst b
  obtain ⟨hx,ex⟩ := Classical.choose_spec (left z)
  obtain ⟨hy,ey⟩ := Classical.choose_spec (right j)
  change z j = true ↔ ∃ c l, (F l).Test (f z).val (d j).val c
  rw [← h]
  constructor
  · rintro ⟨c,g⟩
    exact ⟨c,i,⟨hx,hy⟩,q j,ey,ex.symm ▸ g⟩
  · rintro ⟨c,l,⟨hl,_⟩,p,hp,g⟩
    have e := hs.1 i l _ hx hl
    subst l
    have e := (F i).unique _ _ _ hp ey
    subst p
    exact ⟨c,ex ▸ g⟩

theorem Pattern.legality_L (A : Pattern) (hn : 0 < n) :
    Reduces (indexTask n) (legality (A.L.task n)) := by
  obtain ⟨i,hi⟩ := A.every 1 (by decide)
  let t := Blocks.many i (n-1)
  let L := Blocks.build (fun j => (A.F j).blockL) t
  have w : A.L.width t = n := by
    rw [A.L_len, Blocks.sum_many]
    change (n-1+1) * (A.F i).len = n
    rw [hi,mul_one]
    omega
  apply A.L.sep.legality_hard t w
  have cap : L.P.cap = n := by
    unfold L
    rw [Blocks.build_par,Blocks.sum_many]
    change (n-1+1) * 1 = n
    omega
  change (L.P.series L.S).legalReads n
  rw [← cap]
  exact Net.legalLeft _ _

theorem Pattern.legality_R (A : Pattern) (hn : 0 < n) :
    Reduces (indexTask n) (legality (A.R.task n)) := by
  obtain ⟨i,hi⟩ := A.every n hn
  let L := (A.F i).blockR
  apply A.R.sep.legality_hard (Blocks.last i) hi
  change (L.P.series L.S).legalReads n
  rw [← hi]
  exact Net.legalRight _ _

theorem Expr.legality_hard {a : Expr} (h : a ≠ .B) (hn : 0 < n) :
    Reduces (indexTask n) (legality (a.compile.task n)) := by
  cases a with
  | B => exact False.elim (h rfl)
  | L a => exact a.compile.legality_L hn
  | R a => exact a.compile.legality_R hn

theorem Expr.reject_all (a : Expr) (n : ℕ) :
    Deterministic (rejection (a.compile.task n)) ((2*a.depth+1)*n) := by
  haveI := a.finite.1
  apply Exact.send_all (rejection_unique (a.compile.sep.functional n))
  rw [card_word,a.alphabet.1,←pow_mul]

end FirstBatch.II
