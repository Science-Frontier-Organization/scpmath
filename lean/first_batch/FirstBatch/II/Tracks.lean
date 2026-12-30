import FirstBatch.II.Layer

/-!
# The column tracks of §3.2

Start flags are checked even in a bypassed child. At an L-block the
selection is a single head mark, and at an R-block it activates the child.
Both active and idle R-blocks also contain one bundle mark.
-/

namespace FirstBatch.II

abbrev Track (A : Type) := List (Bool × A)
abbrev flags {A : Type} (w : Track A) := w.map Prod.fst
abbrev payload {A : Type} (w : Track A) := w.map Prod.snd

def Head (a : Bool) (w : List Bool) := ∃ n, w = a :: List.replicate n false

def Mark (w : List Bool) (i : Nat) :=
  ∃ j, w = List.replicate i false ++ true :: List.replicate j false

def readBit (w : List Bool) (i : Nat) := w[i]?.getD false

theorem Mark.unique {w : List Bool} {i j : Nat} (h : Mark w i) (g : Mark w j) :
    i = j := by
  have idx : ∀ k, Mark w k → w.idxOf true = k := by
    rintro k ⟨l,he⟩
    simp [he, List.idxOf_append, List.mem_replicate]
  exact (idx i h).symm.trans (idx j g)

theorem Head.unique {w : List Bool} {a b : Bool} (h : Head a w) (g : Head b w) :
    a = b := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,he⟩ := g
  exact (List.cons.inj he).1

theorem Head.read {w : List Bool} {a : Bool} (h : Head a w) : readBit w 0 = a := by
  obtain ⟨n,rfl⟩ := h
  rfl

theorem Mark.exists_word {n : Nat} (i : Fin n) :
    ∃ w, w.length = n ∧ Mark w i.val := by
  refine ⟨List.replicate i.val false ++ true :: List.replicate (n - i.val - 1) false,
    ?_, _, rfl⟩
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

theorem Head.exists_word {n : Nat} (h : 0 < n) (a : Bool) :
    ∃ w, w.length = n ∧ Head a w := by
  refine ⟨a :: List.replicate (n - 1) false, ?_, _, rfl⟩
  simp only [List.length_replicate, List.length_cons]
  omega

theorem paint_exists {n : Nat} (c : Bits n) :
    ∃ w : List Bool, w.length = n ∧ (fun i : Fin n => readBit w i.val) = c := by
  refine ⟨List.ofFn c, List.length_ofFn, ?_⟩
  funext i
  have hi : i.val < (List.ofFn c).length := by simp
  simp [readBit, List.getElem?_eq_getElem hi, List.getElem_ofFn]

variable {X Y : Type}

theorem overlay (x : List X) (w : List Bool) (h : w.length = x.length) :
    ∃ y : Track X, payload y = x ∧ flags y = w := by
  exact ⟨w.zip x, List.map_snd_zip (Nat.le_of_eq h.symm), List.map_fst_zip (Nat.le_of_eq h)⟩

theorem overlayHead (x : List X) (a : Bool) (h : 0 < x.length) :
    ∃ y : Track X, payload y = x ∧ Head a (flags y) := by
  obtain ⟨w,hw,g⟩ := Head.exists_word h a
  obtain ⟨y,hy,he⟩ := overlay x w hw
  exact ⟨y,hy,by rw [he]; exact g⟩

theorem overlayStart (x : List X) (w : List Bool) (h : w.length = x.length)
    (hn : 0 < x.length) :
    ∃ y : Track (Bool × X), payload (payload y) = x ∧
      Head true (flags y) ∧ flags (payload y) = w := by
  obtain ⟨z,hz,g⟩ := overlay x w h
  have l : 0 < z.length := by simpa [← hz, payload] using hn
  obtain ⟨y,hy,h'⟩ := overlayHead z true l
  exact ⟨y, by rw [hy,hz], h', by rw [hy,g]⟩

def base (n : Nat) (hn : 0 < n) : Chart Bool Bool where
  len := n
  pos := hn
  left := fun x => x.length = n
  right := fun y => y.length = n
  lenL := fun _ h => h
  lenR := fun _ h => h
  net := Net.bundle n hn
  paint := fun x i => readBit x i.val
  trace := fun y p => Mark y p.val
  unique := fun _ _ _ h g => Fin.ext (h.unique g)
  ontoL := paint_exists
  ontoR := Mark.exists_word

/-- Alice's two new tracks are starts and new colors, in that order. -/
abbrev NewX (X : Type) := Bool × Bool × X
abbrev LY (Y : Type) := Bool × Bool × Y
abbrev RY (Y : Type) := Bool × Bool × Bool × Y

abbrev old {A : Type} (w : Track (Bool × A)) := payload (payload w)
abbrev fresh {A : Type} (w : Track (Bool × A)) := flags (payload w)

namespace Chart

variable (C : Chart X Y)

def LeftTrack (x : List (NewX X)) := Head true (flags x) ∧ C.left (old x)
def RightL (y : List (LY Y)) := Head true (flags y) ∧ C.right (old y)
def RightR (y : List (RY Y)) := Head true (flags y) ∧ C.right (payload (old y))

theorem writeColors (c : C.net.Paint) (d : Bits C.len) :
    ∃ x : List (NewX X), C.LeftTrack x ∧ C.paint (old x) = c ∧
      (fun i : Fin C.len => readBit (fresh x) i.val) = d := by
  obtain ⟨u,hu,h⟩ := C.ontoL c
  obtain ⟨w,hw,g⟩ := paint_exists d
  obtain ⟨x,hx,j,a⟩ := overlayStart u w (hw.trans (C.lenL _ hu).symm) (by rw [C.lenL _ hu]; exact C.pos)
  change old x = u at hx
  change fresh x = w at a
  exact ⟨x, ⟨j, hx.symm ▸ hu⟩, by rw [hx,h], by rw [a,g]⟩

def blockL : Layer (NewX X) (LY Y) where
  len := C.len
  pos := C.pos
  left := C.LeftTrack
  right := C.RightL
  lenL := fun x h => by simpa [old,payload] using C.lenL _ h.2
  lenR := fun y h => by simpa [old,payload] using C.lenR _ h.2
  P := Net.bundle 1 (by decide)
  S := C.net
  pcol := fun x _ => readBit (fresh x) 0
  scol := fun x => C.paint (old x)
  pm := fun y p => Head p.isSome (fresh y)
  sm := fun y => C.trace (old y)
  pu := by
    intro y p q h g
    have a := Head.unique h g
    rcases p with _ | p <;> rcases q with _ | q <;> simp at a ⊢
    exact Fin.ext (by omega)
  su := fun _ => C.unique _
  ontoL := by
    intro c d
    obtain ⟨x,hx,h,g⟩ := C.writeColors d (fun _ => c ⟨0,by decide⟩)
    refine ⟨x,hx,?_,h⟩
    funext i
    have h0 : (⟨0,by decide⟩ : Fin 1) = i := Fin.ext (by omega)
    exact (congrFun g ⟨0,C.pos⟩).trans (congrArg c h0)
  ontoR := by
    intro p s
    obtain ⟨y,hy,h⟩ := C.ontoR s
    have l : 0 < y.length := by rw [C.lenR _ hy]; exact C.pos
    obtain ⟨w,hw,g⟩ := Head.exists_word l p.isSome
    obtain ⟨u,hu,j,a⟩ := overlayStart y w hw l
    refine ⟨u, ⟨j, ?_⟩, ?_, ?_⟩
    · rw [show old u = y from hu]; exact hy
    · rw [show fresh u = w from a]; exact g
    · rw [show old u = y from hu]; exact h

def childTrace (y : List (RY Y)) : Option C.net.Path → Prop
  | none => Head false (fresh y)
  | some p => Head true (fresh y) ∧ C.trace (payload (old y)) p

theorem child_unique (y : List (RY Y)) (p q : Option C.net.Path) :
    C.childTrace y p → C.childTrace y q → p = q := by
  rcases p with _ | p <;> rcases q with _ | q
  · exact fun _ _ => rfl
  · exact fun h g => by cases Head.unique h g.1
  · exact fun h g => by cases Head.unique h.1 g
  · exact fun h g => congrArg some (C.unique _ _ _ h.2 g.2)

def blockR : Layer (NewX X) (RY Y) where
  len := C.len
  pos := C.pos
  left := C.LeftTrack
  right := C.RightR
  lenL := fun x h => by simpa [old,payload] using C.lenL _ h.2
  lenR := fun y h => by simpa [old,payload] using C.lenR _ h.2
  P := C.net
  S := Net.bundle C.len C.pos
  pcol := fun x => C.paint (old x)
  scol := fun x i => readBit (fresh x) i.val
  pm := C.childTrace
  sm := fun y i => Mark (flags (old y)) i.val
  pu := C.child_unique
  su := fun _ _ _ h g => Fin.ext (h.unique g)
  ontoL := C.writeColors
  ontoR := by
    intro p i
    have pick : ∃ y, C.right y ∧ ∀ r, p = some r → C.trace y r := by
      cases p with
      | none =>
        obtain ⟨y,hy⟩ := C.exists_right
        exact ⟨y,hy,fun r h => by cases h⟩
      | some p =>
        obtain ⟨y,hy,h⟩ := C.ontoR p
        exact ⟨y,hy,fun r e => Option.some.inj e ▸ h⟩
    obtain ⟨y,hy,h⟩ := pick
    obtain ⟨w,hw,g⟩ := Mark.exists_word i
    obtain ⟨z,hz,j⟩ := overlay y w (hw.trans (C.lenR _ hy).symm)
    have l : 0 < z.length := by
      have : z.length = C.len := by simpa [payload] using (congrArg List.length hz).trans (C.lenR _ hy)
      rw [this]; exact C.pos
    obtain ⟨v,hv,hv'⟩ := Head.exists_word l p.isSome
    obtain ⟨u,hu,a,d⟩ := overlayStart z v hv l
    change old u = z at hu
    change fresh u = v at d
    refine ⟨u, ⟨a, ?_⟩, ?_, ?_⟩
    · rw [hu,hz]; exact hy
    · cases p with
      | none => change Head false (fresh u); rw [d]; exact hv'
      | some p =>
        refine ⟨by rw [d]; exact hv', ?_⟩
        rw [hu,hz]; exact h _ rfl
    · rw [hu,j]; exact g

end Chart
end FirstBatch.II
