import FirstBatch.II.Synchronous

/-!
# From a family of shapes to the fixed-length communication task

Every reduction below is a pair of separate total maps. Arbitrary defaults
are used only on inputs with no corresponding legal pair.
-/

namespace FirstBatch.II

variable {I X Y A B : Type}

abbrev Word (X : Type) (n : Nat) := { x : List X // x.length = n }

def wordTask (F : I → Chart X Y) (n : Nat) : Task (Word X n) (Word Y n) :=
  fun x y b => ∃ i, (F i).Test x.val y.val b

def Functional (H : Task X Y) := ∀ x y b c, H x y b → H x y c → b = c

theorem Separated.functional {F : I → Chart X Y} (h : Separated F) (n : Nat) :
    Functional (wordTask F n) := by
  rintro x y b c ⟨i,hi⟩ ⟨j,hj⟩
  cases h.1 _ _ _ hi.1.1 hj.1.1
  exact hi.uniqueBit hj

theorem word_iff {F : I → Chart X Y} {n : Nat} (x : Word X n) (y : Word Y n) (b : Bool) :
    Answers F b (x.val.zip y.val) ↔ wordTask F n x y b := by
  have e := x.property.trans y.property.symm
  unfold Answers UnionLang Chart.ok wordTask tapeX tapeY
  simp only [List.map_fst_zip (Nat.le_of_eq e),List.map_snd_zip (Nat.le_of_eq e.symm)]

theorem fold_pair (s : X) (t : Y) (f : X → A → X) (g : Y → A → Y)
    (w : List A) : w.foldl (fun p a => (f p.1 a, g p.2 a)) (s,t) =
    (w.foldl f s, w.foldl g t) := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih => exact ih _ _

/-- A single machine for all lengths, with output `none` precisely off the domain. -/
theorem RegularCharts.machine {F : I → Chart X Y} (h : RegularCharts F)
    (hs : Separated F) :
    ∃ M : Machine (X × Y) (Option Bool),
      ∀ w b, M.eval w = some b ↔ Answers F b w := by
  classical
  obtain ⟨U,hU⟩ := (h.2 true).machine
  obtain ⟨V,hV⟩ := (h.2 false).machine
  let answer := fun p : U.Q × V.Q =>
    if U.out p.1 then some true else if V.out p.2 then some false else none
  let M : Machine (X × Y) (Option Bool) :=
    ⟨U.Q × V.Q, .prod U.small V.small, (U.start,V.start),
      fun p a => (U.step p.1 a,V.step p.2 a), answer⟩
  refine ⟨M, ?_⟩
  intro w b
  have disj : Answers F true w → Answers F false w → False := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    cases hs.1 _ _ _ hi.1.1 hj.1.1
    cases Chart.Test.uniqueBit hi hj
  have out : M.eval w =
      if U.eval w then some true else if V.eval w then some false else none := by
    unfold Machine.eval
    change answer (w.foldl (fun p a => (U.step p.1 a,V.step p.2 a)) (U.start,V.start)) = _
    rw [fold_pair]
  rw [out]
  by_cases u : U.eval w
  · have a := (hU w).mp u
    have d : ¬ Answers F false w := disj a
    cases b <;> simp [u,a,d]
  · have a := mt (hU w).mpr u
    by_cases v : V.eval w
    · have c := (hV w).mp v
      cases b <;> simp [u,v,a,c]
    · have c := mt (hV w).mpr v
      cases b <;> simp [u,v,a,c]

namespace Net

/-- The game of Lemma 2, including the requirement that the networks coincide. -/
def family (F : I → Net) : Task ((i : I) × (F i).Paint) ((i : I) × (F i).Path) :=
  fun x y b => ∃ i c p, x = ⟨i,c⟩ ∧ y = ⟨i,p⟩ ∧ (F i).Mono c p b

theorem family_equivalence (F : I → Net) {k : Nat}
    (bound : ∀ i, (F i).cap ≤ k) (attained : ∃ i, (F i).cap = k) :
    SameCost (family F) (indexTask k) := by
  constructor
  · refine ⟨fun x => pad ((F x.1).readCut x.2),
      fun y => ((F y.1).pick y.2).castLE (bound y.1), ?_⟩
    rintro _ _ b ⟨i,c,p,rfl,rfl,h⟩
    exact (pad_cast (bound i) _ _).trans ((F i).readCut_correct c p b h)
  · obtain ⟨i,rfl⟩ := attained
    exact (F i).local_equivalence.2.trans
      ⟨fun c => ⟨i,c⟩,fun p => ⟨i,p⟩,fun c p _ h => ⟨i,c,p,rfl,rfl,h⟩⟩

end Net

def Maximum (F : I → Chart X Y) (n k : Nat) :=
  (∀ i, (F i).len = n → (F i).net.cap ≤ k) ∧ ∃ i, (F i).len = n ∧ (F i).net.cap = k

theorem Maximum.positive {F : I → Chart X Y} {n k : Nat} (h : Maximum F n k) :
    0 < k := by
  obtain ⟨i,_,rfl⟩ := h.2
  exact (F i).net.pos

theorem Maximum.unique {F : I → Chart X Y} {n k m : Nat}
    (h : Maximum F n k) (g : Maximum F n m) : k = m := by
  obtain ⟨i,hi,rfl⟩ := h.2
  obtain ⟨j,hj,rfl⟩ := g.2
  exact Nat.le_antisymm (g.1 _ hi) (h.1 _ hj)

theorem partial_map {H : X → Y → Prop} (d : Y)
    (u : ∀ x y y', H x y → H x y' → y = y') :
    ∃ f : X → Y, ∀ x y, H x y → f x = y := by
  classical
  refine ⟨fun x => if h : ∃ y, H x y then Classical.choose h else d, ?_⟩
  intro x y h
  have hx : ∃ z, H x z := ⟨y,h⟩
  simp only [dif_pos hx]
  exact u _ _ _ (Classical.choose_spec hx) h

def atLength (F : I → Chart X Y) (n : Nat) (i : { i // (F i).len = n }) := (F i).net

/-- Separated encodings give genuine local reductions in both directions. -/
theorem Separated.paths {F : I → Chart X Y} (hs : Separated F) {n : Nat}
    (ha : ∃ i, (F i).len = n) :
    SameCost (wordTask F n) (Net.family (atLength F n)) := by
  let J := { i // (F i).len = n }
  let N := atLength F n
  obtain ⟨i,hi⟩ := ha
  let j₀ : J := ⟨i,hi⟩
  let left : Word X n → ((j : J) × (N j).Paint) → Prop :=
    fun x z => (F z.1).left x.val ∧ (F z.1).paint x.val = z.2
  let right : Word Y n → ((j : J) × (N j).Path) → Prop :=
    fun y z => (F z.1).right y.val ∧ (F z.1).trace y.val z.2
  have lx : ∀ x z z', left x z → left x z' → z = z' := by
    rintro x ⟨⟨a,ah⟩,p⟩ ⟨⟨b,bh⟩,q⟩ ⟨ha,hp⟩ ⟨hb,hq⟩
    have e : a = b := hs.1 _ _ _ ha hb
    subst b
    have g : p = q := hp.symm.trans hq
    cases g
    rfl
  have ry : ∀ y z z', right y z → right y z' → z = z' := by
    rintro y ⟨⟨a,ah⟩,p⟩ ⟨⟨b,bh⟩,q⟩ ⟨ha,hp⟩ ⟨hb,hq⟩
    have e : a = b := hs.2 _ _ _ ha hb
    subst b
    have g : p = q := (F a).unique _ _ _ hp hq
    cases g
    rfl
  constructor
  · obtain ⟨f,hf⟩ := partial_map (H := left) ⟨j₀,fun _ => false⟩ lx
    obtain ⟨g,hg⟩ := partial_map (H := right) ⟨j₀,(F i).net.pack ⟨0,(F i).net.pos⟩⟩ ry
    refine ⟨f,g,?_⟩
    rintro x y b ⟨a,⟨hx,hy⟩,p,hp,hm⟩
    let j : J := ⟨a,((F a).lenL _ hx).symm.trans x.property⟩
    exact ⟨j,(F a).paint x.val,p,hf x _ ⟨hx,rfl⟩,hg y _ ⟨hy,hp⟩,hm⟩
  · have ex : ∀ z : (j : J) × (N j).Paint, ∃ x : Word X n, left x z := by
      rintro ⟨⟨a,ah⟩,p⟩
      obtain ⟨x,hx,h⟩ := (F a).ontoL p
      exact ⟨⟨x,((F a).lenL _ hx).trans ah⟩,hx,h⟩
    have ey : ∀ z : (j : J) × (N j).Path, ∃ y : Word Y n, right y z := by
      rintro ⟨⟨a,ah⟩,p⟩
      obtain ⟨y,hy,h⟩ := (F a).ontoR p
      exact ⟨⟨y,((F a).lenR _ hy).trans ah⟩,hy,h⟩
    let f := fun z => Classical.choose (ex z)
    let g := fun z => Classical.choose (ey z)
    refine ⟨f,g,?_⟩
    rintro _ _ b ⟨j,c,p,rfl,rfl,hm⟩
    have hx : left (f ⟨j,c⟩) ⟨j,c⟩ := Classical.choose_spec (ex _)
    have hy : right (g ⟨j,p⟩) ⟨j,p⟩ := Classical.choose_spec (ey _)
    refine ⟨j,⟨hx.1,hy.1⟩,p,hy.2,?_⟩
    exact hx.2.symm ▸ hm

theorem Separated.local {F : I → Chart X Y} (hs : Separated F) {n k : Nat}
    (h : Maximum F n k) : SameCost (wordTask F n) (indexTask k) := by
  obtain ⟨i,hi,hm⟩ := h.2
  exact (hs.paths ⟨i,hi⟩).trans (Net.family_equivalence _ (fun j => h.1 _ j.2)
    ⟨⟨i,hi⟩,hm⟩)

end FirstBatch.II
