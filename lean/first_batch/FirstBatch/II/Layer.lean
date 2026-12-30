import FirstBatch.II.Network

/-!
# Local encodings

A `Frame` recognizes the shape alone. A `Chart` additionally reads colors
and a (possibly invalid) path from the two separate words. A `Layer` keeps
the parallel component and the serial component separate until all blocks
have been concatenated. Its optional first path is absent on an idle block.
Malformed markings need not represent any path, even an idle one.
-/

namespace FirstBatch.II

variable {X Y : Type}

structure Frame (X Y : Type) where
  len : Nat
  pos : 0 < len
  left : List X → Prop
  right : List Y → Prop
  lenL : ∀ x, left x → x.length = len
  lenR : ∀ y, right y → y.length = len

namespace Frame

def Fits (F : Frame X Y) (x : List X) (y : List Y) := F.left x ∧ F.right y

theorem eq_len {F : Frame X Y} {x : List X} {y : List Y}
    (h : F.Fits x y) : x.length = y.length :=
  (F.lenL _ h.1).trans (F.lenR _ h.2).symm

def join (F G : Frame X Y) : Frame X Y where
  len := F.len + G.len
  pos := Nat.add_pos_left F.pos _
  left := fun x => F.left (x.take F.len) ∧ G.left (x.drop F.len)
  right := fun y => F.right (y.take F.len) ∧ G.right (y.drop F.len)
  lenL := by
    rintro x ⟨h, j⟩
    simpa [List.length_append] using
      (show (x.take F.len ++ x.drop F.len).length = F.len + G.len by
        rw [List.length_append, F.lenL _ h, G.lenL _ j])
  lenR := by
    rintro y ⟨h, j⟩
    simpa [List.length_append] using
      (show (y.take F.len ++ y.drop F.len).length = F.len + G.len by
        rw [List.length_append, F.lenR _ h, G.lenR _ j])

theorem join_left {F G : Frame X Y} {u v : List X}
    (hu : F.left u) (hv : G.left v) : (F.join G).left (u ++ v) := by
  simp only [join, ← F.lenL u hu, List.take_left, List.drop_left]
  exact ⟨hu, hv⟩

theorem join_right {F G : Frame X Y} {u v : List Y}
    (hu : F.right u) (hv : G.right v) : (F.join G).right (u ++ v) := by
  simp only [join, ← F.lenR u hu, List.take_left, List.drop_left]
  exact ⟨hu, hv⟩

end Frame

structure Chart (X Y : Type) extends Frame X Y where
  net : Net
  paint : List X → net.Paint
  trace : List Y → net.Path → Prop
  unique : ∀ y p p', trace y p → trace y p' → p = p'
  ontoL : ∀ c, ∃ x, left x ∧ paint x = c
  ontoR : ∀ p, ∃ y, right y ∧ trace y p

namespace Chart

variable (C : Chart X Y)

def Test (x : List X) (y : List Y) (b : Bool) : Prop :=
  C.Fits x y ∧ ∃ p, C.trace y p ∧ C.net.Mono (C.paint x) p b

theorem Test.uniqueBit {C : Chart X Y} {x : List X} {y : List Y} {b b' : Bool}
    (h : C.Test x y b) (h' : C.Test x y b') : b = b' := by
  obtain ⟨_, p, hp, hm⟩ := h
  obtain ⟨_, q, hq, hn⟩ := h'
  cases C.unique y p q hp hq
  exact hm.unique hn

theorem Test.fits {C : Chart X Y} {x : List X} {y : List Y} {b : Bool}
    (h : C.Test x y b) : C.Fits x y := h.1

theorem Test.eq_len {C : Chart X Y} {x : List X} {y : List Y} {b : Bool}
    (h : C.Test x y b) : x.length = y.length := Frame.eq_len h.1

theorem exists_left : ∃ x, C.left x := by
  obtain ⟨x, h, _⟩ := C.ontoL (fun _ => false)
  exact ⟨x, h⟩

theorem exists_right : ∃ y, C.right y := by
  obtain ⟨y, h, _⟩ := C.ontoR (C.net.pack ⟨0, C.net.pos⟩)
  exact ⟨y, h⟩

theorem all_colors (b : Bool) :
    ∃ x, C.left x ∧ ∀ y, C.Test x y b ↔ C.right y ∧ ∃ p, C.trace y p := by
  obtain ⟨x, hx, he⟩ := C.ontoL (fun _ => b)
  exact ⟨x, hx, fun y => by simp [Test, Frame.Fits, hx, he]⟩

end Chart

/-- The first component is in parallel across blocks. The second is in series. -/
structure Layer (X Y : Type) extends Frame X Y where
  P : Net
  S : Net
  pcol : List X → P.Paint
  scol : List X → S.Paint
  pm : List Y → Option P.Path → Prop
  sm : List Y → S.Path → Prop
  pu : ∀ y p p', pm y p → pm y p' → p = p'
  su : ∀ y s s', sm y s → sm y s' → s = s'
  ontoL : ∀ c d, ∃ x, left x ∧ pcol x = c ∧ scol x = d
  ontoR : ∀ p s, ∃ y, right y ∧ pm y p ∧ sm y s

namespace Layer

variable (L R : Layer X Y)

def chart : Chart X Y where
  toFrame := L.toFrame
  net := L.P.series L.S
  paint := fun x => Sum.elim (L.pcol x) (L.scol x)
  trace := fun y p => L.pm y (some p.1) ∧ L.sm y p.2
  unique := by
    rintro y ⟨p,s⟩ ⟨p',s'⟩ ⟨hp,hs⟩ ⟨hp',hs'⟩
    exact Prod.ext (Option.some.inj (L.pu _ _ _ hp hp')) (L.su _ _ _ hs hs')
  ontoL := by
    intro c
    obtain ⟨x, hx, h, g⟩ := L.ontoL (fun e => c (.inl e)) (fun e => c (.inr e))
    refine ⟨x, hx, ?_⟩
    funext e
    cases e <;> simp [h, g]
  ontoR := by
    rintro ⟨p,s⟩
    exact L.ontoR (some p) s

def Serial (x : List X) (y : List Y) (b : Bool) :=
  ∃ s, L.sm y s ∧ L.S.Mono (L.scol x) s b

def Parallel (x : List X) (y : List Y) (b : Bool) :=
  ∃ p, L.pm y (some p) ∧ L.P.Mono (L.pcol x) p b

def Idle (x : List X) (y : List Y) (b : Bool) :=
  L.Fits x y ∧ L.pm y none ∧ L.Serial x y b

def Live (x : List X) (y : List Y) (b : Bool) :=
  L.Fits x y ∧ L.Parallel x y b ∧ L.Serial x y b

theorem live_iff {x : List X} {y : List Y} {b : Bool} :
    L.chart.Test x y b ↔ L.Live x y b := by
  constructor
  · rintro ⟨h, ⟨p,s⟩, ⟨hp, hs⟩, hm⟩
    obtain ⟨a, d⟩ := (Net.series_mono _ _ _ _ p s b).mp hm
    exact ⟨h, ⟨p,hp,a⟩, s,hs,d⟩
  · rintro ⟨h, ⟨p,hp,a⟩, s,hs,d⟩
    exact ⟨h, (p,s), ⟨hp,hs⟩, (Net.series_mono _ _ _ _ p s b).mpr ⟨a,d⟩⟩

def splitP {A B : Type} : Option (Sum A B) → Option A × Option B
  | none => (none,none)
  | some (.inl p) => (some p, none)
  | some (.inr q) => (none, some q)

theorem splitP_inj {A B : Type} (p q : Option (Sum A B))
    (h : splitP p = splitP q) : p = q := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> simp_all [splitP]

def join : Layer X Y where
  toFrame := L.toFrame.join R.toFrame
  P := L.P.parallel R.P
  S := L.S.series R.S
  pcol := fun x => Sum.elim (L.pcol (x.take L.len)) (R.pcol (x.drop L.len))
  scol := fun x => Sum.elim (L.scol (x.take L.len)) (R.scol (x.drop L.len))
  pm := fun y p => L.pm (y.take L.len) (splitP p).1 ∧ R.pm (y.drop L.len) (splitP p).2
  sm := fun y s => L.sm (y.take L.len) s.1 ∧ R.sm (y.drop L.len) s.2
  pu := by
    rintro y p q ⟨h,j⟩ ⟨a,b⟩
    exact splitP_inj _ _ (Prod.ext (L.pu _ _ _ h a) (R.pu _ _ _ j b))
  su := by
    rintro y p q ⟨h,j⟩ ⟨a,b⟩
    exact Prod.ext (L.su _ _ _ h a) (R.su _ _ _ j b)
  ontoL := by
    intro c d
    obtain ⟨x,hx,h,j⟩ := L.ontoL (fun e => c (.inl e)) (fun e => d (.inl e))
    obtain ⟨x',hx',a,b⟩ := R.ontoL (fun e => c (.inr e)) (fun e => d (.inr e))
    refine ⟨x ++ x', Frame.join_left hx hx', ?_, ?_⟩ <;>
      simp only [← L.lenL x hx, List.take_left, List.drop_left] <;>
      funext e <;> cases e <;> simp [h, j, a, b]
  ontoR := by
    rintro p ⟨s,t⟩
    obtain ⟨y,hy,h,j⟩ := L.ontoR (splitP p).1 s
    obtain ⟨y',hy',a,b⟩ := R.ontoR (splitP p).2 t
    refine ⟨y ++ y', Frame.join_right hy hy', ?_⟩
    simp only [← L.lenR y hy, List.take_left, List.drop_left]
    exact ⟨⟨h,a⟩,j,b⟩

variable (x : List X) (y : List Y) (b : Bool)

theorem serial_join :
    (L.join R).Serial x y b ↔
    L.Serial (x.take L.len) (y.take L.len) b ∧ R.Serial (x.drop L.len) (y.drop L.len) b := by
  constructor
  · rintro ⟨⟨s,t⟩,⟨h,j⟩,g⟩
    obtain ⟨a,d⟩ := (Net.series_mono _ _ _ _ s t b).mp g
    exact ⟨⟨s,h,a⟩, t,j,d⟩
  · rintro ⟨⟨s,h,a⟩,t,j,d⟩
    exact ⟨(s,t),⟨h,j⟩,(Net.series_mono _ _ _ _ s t b).mpr ⟨a,d⟩⟩

theorem parallel_join :
    (L.join R).Parallel x y b ↔
    L.Parallel (x.take L.len) (y.take L.len) b ∧ R.pm (y.drop L.len) none ∨
    L.pm (y.take L.len) none ∧ R.Parallel (x.drop L.len) (y.drop L.len) b := by
  constructor
  · rintro ⟨p,⟨h,j⟩,g⟩
    cases p with
    | inl s =>
      exact Or.inl ⟨⟨s,h,(Net.parallel_mono_left _ _ _ _ s b).mp g⟩, j⟩
    | inr t =>
      exact Or.inr ⟨h, t,j,(Net.parallel_mono_right _ _ _ _ t b).mp g⟩
  · rintro (⟨⟨s,h,a⟩,j⟩ | ⟨h,t,j,d⟩)
    · exact ⟨.inl s,⟨h,j⟩,(Net.parallel_mono_left _ _ _ _ s b).mpr a⟩
    · exact ⟨.inr t,⟨h,j⟩,(Net.parallel_mono_right _ _ _ _ t b).mpr d⟩

theorem idle_join :
    (L.join R).Idle x y b ↔
    L.Idle (x.take L.len) (y.take L.len) b ∧ R.Idle (x.drop L.len) (y.drop L.len) b := by
  unfold Idle
  rw [serial_join]
  constructor
  · rintro ⟨⟨⟨a,h⟩,c,d⟩, ⟨p,q⟩, s,t⟩
    exact ⟨⟨⟨a,c⟩,p,s⟩, ⟨h,d⟩,q,t⟩
  · rintro ⟨⟨⟨a,c⟩,p,s⟩, ⟨h,d⟩,q,t⟩
    exact ⟨⟨⟨a,h⟩,c,d⟩, ⟨p,q⟩, s,t⟩

theorem live_join :
    (L.join R).Live x y b ↔
    L.Live (x.take L.len) (y.take L.len) b ∧ R.Idle (x.drop L.len) (y.drop L.len) b ∨
    L.Idle (x.take L.len) (y.take L.len) b ∧ R.Live (x.drop L.len) (y.drop L.len) b := by
  unfold Live
  rw [parallel_join, serial_join]
  constructor
  · rintro ⟨⟨⟨a,h⟩,c,d⟩, (⟨p,q⟩ | ⟨p,q⟩), s,t⟩
    · exact Or.inl ⟨⟨⟨a,c⟩,p,s⟩, ⟨h,d⟩,q,t⟩
    · exact Or.inr ⟨⟨⟨a,c⟩,p,s⟩, ⟨h,d⟩,q,t⟩
  · rintro (⟨⟨⟨a,c⟩,p,s⟩, ⟨h,d⟩,q,t⟩ | ⟨⟨⟨a,c⟩,p,s⟩, ⟨h,d⟩,q,t⟩)
    · exact ⟨⟨⟨a,h⟩,c,d⟩, Or.inl ⟨p,q⟩, s,t⟩
    · exact ⟨⟨⟨a,h⟩,c,d⟩, Or.inr ⟨p,q⟩, s,t⟩

end Layer
end FirstBatch.II
