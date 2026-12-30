import FirstBatch.II.Pattern

/-!
# Encodings with zeroes in unused fields

The machine permits arbitrary selection marks in bypassed children and
arbitrary colors away from L heads. Here we exhibit representatives for
which all such fields vanish. The predicates for a particular expression
are defined by structural recursion in `Expr.layout`.
-/

namespace FirstBatch.II

variable {X Y I : Type}

structure Layout (C : Chart X Y) where
  color : List X → Prop
  query : List Y → Prop
  idle : List Y → Prop
  write : ∀ c, ∃ x, C.left x ∧ C.paint x = c ∧ color x
  mark : ∀ p, ∃ y, C.right y ∧ C.trace y p ∧ query y
  erase : ∃ y, C.right y ∧ idle y

structure BlockLayout (C : Layer X Y) where
  color : List X → Prop
  query : List Y → Prop
  idle : List Y → Prop
  write : ∀ c d, ∃ x, C.left x ∧ C.pcol x = c ∧ C.scol x = d ∧ color x
  mark : ∀ p s, ∃ y, C.right y ∧ C.pm y p ∧ C.sm y s ∧ query y
  erase : ∃ y, C.right y ∧ idle y

namespace BlockLayout
variable {L R : Layer X Y}

def join (A : BlockLayout L) (B : BlockLayout R) : BlockLayout (L.join R) where
  color := fun x => A.color (x.take L.len) ∧ B.color (x.drop L.len)
  query := fun y => A.query (y.take L.len) ∧ B.query (y.drop L.len)
  idle := fun y => A.idle (y.take L.len) ∧ B.idle (y.drop L.len)
  write := by
    intro c d
    obtain ⟨x,hx,h,g,h0⟩ := A.write (fun e => c (.inl e)) (fun e => d (.inl e))
    obtain ⟨z,hz,f,j,j0⟩ := B.write (fun e => c (.inr e)) (fun e => d (.inr e))
    refine ⟨x ++ z, Frame.join_left hx hz, ?_, ?_, ?_⟩ <;>
      simp only [Layer.join, ← L.lenL x hx, List.take_left, List.drop_left]
    · funext e
      cases e <;> simp [h,f]
    · funext e
      cases e <;> simp [g,j]
    · exact ⟨h0,j0⟩
  mark := by
    rintro p ⟨s,t⟩
    obtain ⟨y,hy,h,g,h0⟩ := A.mark (Layer.splitP p).1 s
    obtain ⟨z,hz,f,j,j0⟩ := B.mark (Layer.splitP p).2 t
    refine ⟨y ++ z, Frame.join_right hy hz, ?_⟩
    simp only [Layer.join, ← L.lenR y hy, List.take_left, List.drop_left]
    exact ⟨⟨h,f⟩,⟨g,j⟩,h0,j0⟩
  erase := by
    obtain ⟨y,hy,h⟩ := A.erase
    obtain ⟨z,hz,f⟩ := B.erase
    refine ⟨y ++ z, Frame.join_right hy hz, ?_⟩
    simp only [← L.lenR y hy, List.take_left, List.drop_left]
    exact ⟨h,f⟩

def combine {F : I → Layer X Y} (A : ∀ i, BlockLayout (F i)) :
    ∀ t : Blocks I, BlockLayout (Blocks.build F t)
  | .last i => A i
  | .cons i t => (A i).join (combine A t)

def close (A : BlockLayout L) : Layout L.chart where
  color := A.color
  query := A.query
  idle := A.idle
  write := by
    intro c
    obtain ⟨x,hx,h,g,h0⟩ := A.write (fun e => c (.inl e)) (fun e => c (.inr e))
    refine ⟨x,hx,?_,h0⟩
    funext e
    cases e <;> simp [Layer.chart,h,g]
  mark := by
    rintro ⟨p,s⟩
    obtain ⟨y,hy,h,g,h0⟩ := A.mark (some p) s
    exact ⟨y,hy,⟨h,g⟩,h0⟩
  erase := A.erase

end BlockLayout

namespace Layout

def seed (n : Nat) : Layout (seeds n) where
  color := fun _ => True
  query := fun _ => True
  idle := fun y => y = List.replicate (n+1) false
  write := by
    intro c
    obtain ⟨x,h,g⟩ := (seeds n).ontoL c
    exact ⟨x,h,g,trivial⟩
  mark := by
    intro p
    obtain ⟨y,h,g⟩ := (seeds n).ontoR p
    exact ⟨y,h,g,trivial⟩
  erase := ⟨_,List.length_replicate,rfl⟩

variable {C : Chart X Y}

theorem head_track {x : List X} (hx : 0 < x.length) (a : Bool) :
    ∃ z : List (NewX X), old z = x ∧ Head true (flags z) ∧ Head a (fresh z) := by
  obtain ⟨w,h,g⟩ := Head.exists_word hx a
  obtain ⟨z,hz,j,f⟩ := overlayStart x w h hx
  exact ⟨z,hz,j,by rw [show fresh z = w from f]; exact g⟩

def left (A : Layout C) : BlockLayout C.blockL where
  color := fun x => (∃ a, Head a (fresh x)) ∧ A.color (old x)
  query := fun y => A.query (old y)
  idle := fun y => Head false (fresh y) ∧ A.idle (old y)
  write := by
    intro c d
    obtain ⟨x,hx,h,h0⟩ := A.write d
    have l : 0 < x.length := by rw [C.lenL _ hx]; exact C.pos
    obtain ⟨z,hz,j,g⟩ := head_track l (c ⟨0,by decide⟩)
    refine ⟨z, ⟨j,by rw [hz]; exact hx⟩, ?_, by change C.paint (old z) = d; rw [hz,h], ⟨_,g⟩, by rw [hz]; exact h0⟩
    funext i
    exact g.read.trans (congrArg c (Fin.ext (by omega)))
  mark := by
    intro p s
    obtain ⟨y,hy,h,h0⟩ := A.mark s
    have l : 0 < y.length := by rw [C.lenR _ hy]; exact C.pos
    obtain ⟨z,hz,j,g⟩ := head_track l p.isSome
    exact ⟨z,⟨j,by rw [hz]; exact hy⟩,g,by change C.trace (old z) s; rw [hz]; exact h,by rw [hz]; exact h0⟩
  erase := by
    obtain ⟨y,hy,h0⟩ := A.erase
    have l : 0 < y.length := by rw [C.lenR _ hy]; exact C.pos
    obtain ⟨z,hz,j,g⟩ := head_track l false
    exact ⟨z,⟨j,by rw [hz]; exact hy⟩,g,by rw [hz]; exact h0⟩

theorem bundle_track {y : List Y} (hy : C.right y) (a : Bool)
    {w : List Bool} (hw : w.length = C.len) :
    ∃ z : List (RY Y), payload (old z) = y ∧ C.RightR z ∧ Head a (fresh z) ∧
      flags (old z) = w := by
  obtain ⟨u,hu,g⟩ := overlay y w (hw.trans (C.lenR _ hy).symm)
  have l : 0 < u.length := by
    simpa [← hu, payload] using (show 0 < y.length by rw [C.lenR _ hy]; exact C.pos)
  obtain ⟨z,hz,j,h⟩ := head_track l a
  exact ⟨z,by rw [hz,hu],⟨j,by rw [hz,hu]; exact hy⟩,h,by rw [hz,g]⟩

def right (A : Layout C) : BlockLayout C.blockR where
  color := fun x => A.color (old x)
  query := fun y =>
    if readBit (fresh y) 0 then A.query (payload (old y)) else A.idle (payload (old y))
  idle := fun y => Head false (fresh y) ∧ flags (old y) = List.replicate C.len false ∧
    A.idle (payload (old y))
  write := by
    intro c d
    obtain ⟨x,hx,h,h0⟩ := A.write c
    obtain ⟨w,hw,g⟩ := paint_exists d
    obtain ⟨z,hz,j,f⟩ := overlayStart x w (hw.trans (C.lenL _ hx).symm)
      (by rw [C.lenL _ hx]; exact C.pos)
    change old z = x at hz
    change fresh z = w at f
    exact ⟨z,⟨j,by rw [hz]; exact hx⟩,
      by change C.paint (old z) = c; rw [hz,h],
      by change (fun i : Fin C.len => readBit (fresh z) i.val) = d; rw [f]; exact g,
      by rw [hz]; exact h0⟩
  mark := by
    intro p i
    obtain ⟨w,hw,g⟩ := Mark.exists_word i
    cases p with
    | none =>
      obtain ⟨y,hy,h0⟩ := A.erase
      obtain ⟨z,hz,k,j,f⟩ := bundle_track hy false hw
      exact ⟨z,k,j,by change Mark (flags (old z)) i.val; rw [f]; exact g,
        by rw [j.read,hz]; exact h0⟩
    | some p =>
      obtain ⟨y,hy,h,h0⟩ := A.mark p
      obtain ⟨z,hz,k,j,f⟩ := bundle_track hy true hw
      exact ⟨z,k,⟨j,by rw [hz]; exact h⟩,by change Mark (flags (old z)) i.val; rw [f]; exact g,
        by rw [j.read,hz]; exact h0⟩
  erase := by
    obtain ⟨y,hy,h0⟩ := A.erase
    obtain ⟨z,hz,k,j,f⟩ := bundle_track hy false
      (show (List.replicate C.len false).length = C.len from List.length_replicate)
    exact ⟨z,k,j,f,by rw [hz]; exact h0⟩

end Layout

def Expr.layout : (a : Expr) → (i : a.compile.I) → Layout (a.compile.F i)
  | .B, i => Layout.seed i
  | .L a, t =>
    (BlockLayout.combine (F := fun i => (a.compile.F i).blockL)
      (fun i => (a.layout i).left) t).close
  | .R a, t =>
    (BlockLayout.combine (F := fun i => (a.compile.F i).blockR)
      (fun i => (a.layout i).right) t).close

theorem Expr.zero_unused (a : Expr) (i : a.compile.I)
    (c : (a.compile.F i).net.Paint) (p : (a.compile.F i).net.Path) :
    ∃ x y, (a.compile.F i).Fits x y ∧ (a.compile.F i).paint x = c ∧
      (a.compile.F i).trace y p ∧ (a.layout i).color x ∧ (a.layout i).query y := by
  obtain ⟨x,hx,j,g⟩ := (a.layout i).write c
  obtain ⟨y,hy,f,k⟩ := (a.layout i).mark p
  exact ⟨x,y,⟨hx,hy⟩,j,f,g,k⟩

end FirstBatch.II
