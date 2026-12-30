import FirstBatch.II.TrackLang

/-! # Lemma 3, synchronous realization of L and R. -/

namespace FirstBatch.II
variable {X Y I : Type}

theorem blockL_match (C : Chart X Y) (w : PairWord (NewX X) (LY Y)) :
    C.blockL.matching w ↔ Starts w ∧ C.matching (w.map childL) := by
  unfold Frame.matching Frame.Fits
  rw [(childL_tapes w).1, (childL_tapes w).2]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,c⟩,b,d⟩
  · rintro ⟨⟨a,c⟩,b,d⟩
    exact ⟨⟨a,b⟩,c,d⟩

theorem blockR_match (C : Chart X Y) (w : PairWord (NewX X) (RY Y)) :
    C.blockR.matching w ↔ Starts w ∧ C.matching (w.map childR) := by
  unfold Frame.matching Frame.Fits
  rw [(childR_tapes w).1, (childR_tapes w).2]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,c⟩,b,d⟩
  · rintro ⟨⟨a,c⟩,b,d⟩
    exact ⟨⟨a,b⟩,c,d⟩

theorem blockL_serial (C : Chart X Y) (w : PairWord (NewX X) (LY Y)) (b : Bool) :
    (C.blockL.matching w ∧ C.blockL.Serial (tapeX w) (tapeY w) b) ↔
      Starts w ∧ C.ok b (w.map childL) := by
  rw [blockL_match]
  unfold Chart.ok Chart.Test Frame.matching
  rw [(childL_tapes w).1, (childL_tapes w).2]
  exact and_assoc

theorem blockL_idle (C : Chart X Y) (w : PairWord (NewX X) (LY Y)) (b : Bool) :
    C.blockL.idle b w ↔
      (Starts w ∧ Head false (fresh (tapeY w))) ∧ C.ok b (w.map childL) := by
  constructor
  · rintro ⟨h,g,j⟩
    obtain ⟨a,d⟩ := (blockL_serial C w b).mp ⟨h,j⟩
    exact ⟨⟨a,g⟩,d⟩
  · rintro ⟨⟨a,g⟩,d⟩
    obtain ⟨h,j⟩ := (blockL_serial C w b).mpr ⟨a,d⟩
    exact ⟨h,g,j⟩

theorem blockL_live (C : Chart X Y) (w : PairWord (NewX X) (LY Y)) (b : Bool) :
    C.blockL.live b w ↔
      ((Starts w ∧ Head true (fresh (tapeY w))) ∧ readBit (fresh (tapeX w)) 0 = b) ∧
        C.ok b (w.map childL) := by
  constructor
  · rintro ⟨h,⟨p,g,hp⟩,j⟩
    obtain ⟨a,d⟩ := (blockL_serial C w b).mp ⟨h,j⟩
    exact ⟨⟨⟨a,g⟩,Net.bundle_mono.mp hp⟩,d⟩
  · rintro ⟨⟨⟨a,g⟩,hp⟩,d⟩
    obtain ⟨h,j⟩ := (blockL_serial C w b).mpr ⟨a,d⟩
    exact ⟨h,⟨⟨0,by decide⟩,g,Net.bundle_mono.mpr hp⟩,j⟩

theorem blockR_serial (C : Chart X Y) (w : PairWord (NewX X) (RY Y)) (b : Bool)
    (h : C.blockR.matching w) : C.blockR.Serial (tapeX w) (tapeY w) b ↔
      Point (fresh (tapeX w)) (flags (old (tapeY w))) b := by
  have l : (flags (old (tapeY w))).length = C.len := by
    simpa [flags, old, payload, tapeY] using Frame.matching_len h
  exact point_bundle (hn := C.pos) l

theorem blockR_idle (C : Chart X Y) (w : PairWord (NewX X) (RY Y)) (b : Bool) :
    C.blockR.idle b w ↔
      ((Starts w ∧ Head false (fresh (tapeY w))) ∧
        Point (fresh (tapeX w)) (flags (old (tapeY w))) b) ∧ C.matching (w.map childR) := by
  constructor
  · rintro ⟨h,g,j⟩
    obtain ⟨a,d⟩ := (blockR_match C w).mp h
    exact ⟨⟨⟨a,g⟩,(blockR_serial C w b h).mp j⟩,d⟩
  · rintro ⟨⟨⟨a,g⟩,j⟩,d⟩
    have h := (blockR_match C w).mpr ⟨a,d⟩
    exact ⟨h,g,(blockR_serial C w b h).mpr j⟩

theorem blockR_live (C : Chart X Y) (w : PairWord (NewX X) (RY Y)) (b : Bool) :
    C.blockR.live b w ↔
      ((Starts w ∧ Head true (fresh (tapeY w))) ∧
        Point (fresh (tapeX w)) (flags (old (tapeY w))) b) ∧ C.ok b (w.map childR) := by
  constructor
  · rintro ⟨h,⟨p,⟨g,hp⟩,hm⟩,j⟩
    obtain ⟨a,d⟩ := (blockR_match C w).mp h
    refine ⟨⟨⟨a,g⟩,(blockR_serial C w b h).mp j⟩, d, p, ?_⟩
    rw [(childR_tapes w).1,(childR_tapes w).2]
    exact ⟨hp,hm⟩
  · rintro ⟨⟨⟨a,g⟩,j⟩,d,p,hp,hm⟩
    have h := (blockR_match C w).mpr ⟨a,d⟩
    rw [(childR_tapes w).1] at hm
    rw [(childR_tapes w).2] at hp
    exact ⟨h,⟨p,⟨g,hp⟩,hm⟩,(blockR_serial C w b h).mpr j⟩

theorem Reg.onTracks {A B : Type} {G : I → Lang A} {F : I → Lang B}
    {P : Lang B} (f : B → A) (h : Reg P) (g : Reg (UnionLang G))
    (eq : ∀ i w, F i w ↔ P w ∧ G i (w.map f)) :
    Reg (UnionLang F) := by
  apply (h.inter (g.pull f)).congr
  intro w
  constructor
  · rintro ⟨a,i,b⟩
    exact ⟨i,(eq i w).mpr ⟨a,b⟩⟩
  · rintro ⟨i,b⟩
    obtain ⟨a,d⟩ := (eq i w).mp b
    exact ⟨a,i,d⟩

theorem RegularCharts.liftL {F : I → Chart X Y} (h : RegularCharts F) :
    RegularCharts (liftL F) := by
  apply RegularBlocks.iterate (F := fun i => (F i).blockL)
  refine ⟨?_,fun b => ?_,fun b => ?_⟩
  · exact Reg.onTracks childL starts_reg h.1 (fun i w => blockL_match _ w)
  · exact Reg.onTracks childL (starts_reg.inter (fresh_reg false)) (h.2 b)
      (fun i w => blockL_idle _ w b)
  · exact Reg.onTracks childL ((starts_reg.inter (fresh_reg true)).inter (color_reg b)) (h.2 b)
      (fun i w => blockL_live _ w b)

theorem RegularCharts.liftR {F : I → Chart X Y} (h : RegularCharts F) :
    RegularCharts (liftR F) := by
  apply RegularBlocks.iterate (F := fun i => (F i).blockR)
  refine ⟨?_,fun b => ?_,fun b => ?_⟩
  · exact Reg.onTracks childR starts_reg h.1 (fun i w => blockR_match _ w)
  · exact Reg.onTracks childR ((starts_reg.inter (fresh_reg false)).inter (bundle_reg b)) h.1
      (fun i w => blockR_idle _ w b)
  · exact Reg.onTracks childR ((starts_reg.inter (fresh_reg true)).inter (bundle_reg b)) (h.2 b)
      (fun i w => blockR_live _ w b)

end FirstBatch.II
