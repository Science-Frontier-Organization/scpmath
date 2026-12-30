import FirstBatch.II.Blocks
import FirstBatch.II.Scan

/-!
# Synchronous languages of concatenated blocks

All tests here are on a single list of pairs of letters. For a live
sequence, one and only one constituent must be live. The others are
idle, which still includes the serial component and the shape check.
-/

namespace FirstBatch.II

variable {I X Y Z : Type}

abbrev PairWord (X Y : Type) := List (X × Y)
abbrev tapeX (w : PairWord X Y) := w.map Prod.fst
abbrev tapeY (w : PairWord X Y) := w.map Prod.snd

def Frame.matching (F : Frame X Y) (w : PairWord X Y) := F.Fits (tapeX w) (tapeY w)
def Chart.ok (C : Chart X Y) (b : Bool) (w : PairWord X Y) := C.Test (tapeX w) (tapeY w) b
def Layer.idle (L : Layer X Y) (b : Bool) (w : PairWord X Y) := L.Idle (tapeX w) (tapeY w) b
def Layer.live (L : Layer X Y) (b : Bool) (w : PairWord X Y) := L.Live (tapeX w) (tapeY w) b

theorem Frame.matching_len {F : Frame X Y} {w : PairWord X Y} (h : F.matching w) :
    w.length = F.len := by simpa [tapeX] using F.lenL _ h.1

theorem Frame.matching_ne {F : Frame X Y} (h : F.matching []) : False := by
  have l := Frame.matching_len h
  have p := F.pos
  simp only [List.length_nil] at l
  omega

private theorem split_cat {P Q : Lang Z} {n : Nat}
    (len : ∀ u, P u → u.length = n) (w : List Z) :
    (P (w.take n) ∧ Q (w.drop n)) ↔ Cat P Q w := by
  constructor
  · exact fun h => ⟨_,_,(List.take_append_drop n w).symm,h⟩
  · rintro ⟨u,v,rfl,hu,hv⟩
    rw [← len _ hu,List.take_left,List.drop_left]
    exact ⟨hu,hv⟩

namespace Layer
variable (L R : Layer X Y) (b : Bool) (w : PairWord X Y)

theorem match_cat :
    (L.join R).matching w ↔ Cat L.matching R.matching w := by
  rw [← split_cat (n := L.len) (fun _ h => Frame.matching_len h)]
  simp only [Frame.matching, Frame.Fits, tapeX, tapeY, List.map_take, List.map_drop]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,c⟩,b,d⟩
  · rintro ⟨⟨a,c⟩,b,d⟩
    exact ⟨⟨a,b⟩,c,d⟩

theorem idle_cat :
    (L.join R).idle b w ↔ Cat (L.idle b) (R.idle b) w := by
  rw [← split_cat (n := L.len) (fun _ h => Frame.matching_len (F := L.toFrame) h.1)]
  simp only [idle, tapeX, tapeY, List.map_take, List.map_drop, idle_join]

theorem live_cat :
    (L.join R).live b w ↔ Cat (L.live b) (R.idle b) w ∨ Cat (L.idle b) (R.live b) w := by
  rw [← split_cat (P := L.live b) (n := L.len)
    (fun _ h => Frame.matching_len (F := L.toFrame) h.1),
      ← split_cat (P := L.idle b) (n := L.len)
    (fun _ h => Frame.matching_len (F := L.toFrame) h.1)]
  simp only [live, idle, tapeX, tapeY, List.map_take, List.map_drop, live_join]

end Layer

def UnionLang (P : I → Lang Z) (w : List Z) := ∃ i, P i w

theorem cat_union {J : Type} {P : I → Lang Z} {Q : J → Lang Z} {w : List Z} :
    Cat (UnionLang P) (UnionLang Q) w ↔ ∃ i j, Cat (P i) (Q j) w := by
  constructor
  · rintro ⟨x,y,h,⟨i,a⟩,⟨j,b⟩⟩
    exact ⟨i,j,x,y,h,a,b⟩
  · rintro ⟨i,j,x,y,h,a,b⟩
    exact ⟨x,y,h,⟨i,a⟩,j,b⟩

theorem Reg.blocks {P : I → Lang Z} {R : Blocks I → Lang Z}
    (h : Reg (UnionLang P)) (hn : ∀ i, ¬ P i [])
    (last : ∀ i w, R (.last i) w ↔ P i w)
    (cons : ∀ i t w, R (.cons i t) w ↔ Cat (P i) (R t) w) :
    Reg (UnionLang R) := by
  apply Reg.loop h h (fun ⟨i,g⟩ => hn i g)
  intro w
  rw [cat_union]
  constructor
  · rintro ⟨t,ht⟩
    cases t with
    | last i => exact Or.inl ⟨i,(last i w).mp ht⟩
    | cons i t => exact Or.inr ⟨i,t,(cons i t w).mp ht⟩
  · rintro (⟨i,g⟩ | ⟨i,t,g⟩)
    · exact ⟨.last i,(last _ _).mpr g⟩
    · exact ⟨.cons i t,(cons _ _ _).mpr g⟩

def Aligned (F : I → Chart X Y) := UnionLang (fun i => (F i).matching)
def Answers (F : I → Chart X Y) (b : Bool) := UnionLang (fun i => (F i).ok b)

def RegularCharts (F : I → Chart X Y) := Reg (Aligned F) ∧ ∀ b, Reg (Answers F b)

def RegularBlocks (F : I → Layer X Y) :=
  Reg (UnionLang (fun i => (F i).matching)) ∧
  (∀ b, Reg (UnionLang (fun i => (F i).idle b))) ∧
  (∀ b, Reg (UnionLang (fun i => (F i).live b)))

theorem RegularBlocks.iterate {F : I → Layer X Y} (h : RegularBlocks F) :
    RegularCharts (fun w => (Blocks.build F w).chart) := by
  constructor
  · exact Reg.blocks (R := fun t => (Blocks.build F t).matching) h.1
      (fun _ g => Frame.matching_ne g) (fun _ _ => Iff.rfl)
      (fun i t w => Layer.match_cat (F i) (Blocks.build F t) w)
  intro b
  let P := fun i => (F i).idle b
  let Q := fun i => (F i).live b
  let U := fun t => (Blocks.build F t).idle b
  let V := fun t => (Blocks.build F t).live b
  have no : ∀ i, ¬ P i [] := fun i g => Frame.matching_ne (F := (F i).toFrame) g.1
  have hU : Reg (UnionLang U) :=
    Reg.blocks (h.2.1 b) no (fun _ _ => Iff.rfl)
      (fun i t w => Layer.idle_cat (F i) (Blocks.build F t) b w)
  have hV : Reg (UnionLang V) := by
    apply Reg.loop (h.2.1 b) ((h.2.2 b).union ((h.2.2 b).cat hU)) (fun ⟨i,g⟩ => no i g)
    intro w
    change UnionLang V w ↔ (UnionLang Q w ∨ Cat (UnionLang Q) (UnionLang U) w) ∨
      Cat (UnionLang P) (UnionLang V) w
    rw [cat_union,cat_union]
    constructor
    · rintro ⟨t,ht⟩
      cases t with
      | last i => exact Or.inl (Or.inl ⟨i,ht⟩)
      | cons i t =>
        rcases (Layer.live_cat (F i) (Blocks.build F t) b w).mp ht with a | a
        · exact Or.inl (Or.inr ⟨i,t,a⟩)
        · exact Or.inr ⟨i,t,a⟩
    · rintro ((⟨i,g⟩ | ⟨i,t,g⟩) | ⟨i,t,g⟩)
      · exact ⟨.last i,g⟩
      · exact ⟨.cons i t,(Layer.live_cat _ _ _ _).mpr (Or.inl g)⟩
      · exact ⟨.cons i t,(Layer.live_cat _ _ _ _).mpr (Or.inr g)⟩
  exact hV.congr (fun _ => exists_congr (fun t => (Layer.live_iff (Blocks.build F t)).symm))

end FirstBatch.II
