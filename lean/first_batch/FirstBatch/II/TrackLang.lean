import FirstBatch.II.BlockLang

/-! # Regular tests for marks and answers. -/

namespace FirstBatch.II

variable {A X Y I : Type}

def Zeros (w : List Bool) := ∃ n, w = List.replicate n false

theorem zeros_cons (a : Bool) (w : List Bool) :
    Zeros (a::w) ↔ a = false ∧ Zeros w := by
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => cases h
    | succ n =>
      rw [List.replicate_succ] at h
      exact ⟨(List.cons.inj h).1,n,(List.cons.inj h).2⟩
  · rintro ⟨rfl,n,rfl⟩
    exact ⟨n+1,List.replicate_succ.symm⟩

theorem zeros_reg : Reg Zeros :=
  Reg.self (fun _ _ _ h => by rw [zeros_cons,zeros_cons,h])

theorem head_reg (f : A → Bool) (b : Bool) : Reg (fun w => Head b (w.map f)) := by
  apply ((zeros_reg.pull f).first (fun a => f a = b)).congr
  intro w
  constructor
  · rintro ⟨a,u,rfl,h,n,g⟩
    exact ⟨n,by rw [List.map_cons,h,g]⟩
  · rintro ⟨n,h⟩
    cases w with
    | nil => cases h
    | cons a u =>
      exact ⟨a,u,rfl,(List.cons.inj h).1,n,(List.cons.inj h).2⟩

theorem read_reg (f : A → Bool) (b : Bool) :
    Reg (fun w => readBit (w.map f) 0 = b) := by
  apply Reg.self
  intro a u v _
  rfl

theorem Mark.lt {w : List Bool} {i : Nat} (h : Mark w i) : i < w.length := by
  obtain ⟨j,rfl⟩ := h
  simp

def Point (x y : List Bool) (b : Bool) := ∃ i, Mark y i ∧ readBit x i = b

theorem point_cons (a c : Bool) (x y : List Bool) (b : Bool) :
    Point (a::x) (c::y) b ↔ (c = true ∧ Zeros y ∧ a = b) ∨ (c = false ∧ Point x y b) := by
  constructor
  · rintro ⟨i,⟨j,h⟩,g⟩
    cases i with
    | zero =>
      simp only [List.replicate_zero,List.nil_append] at h
      exact Or.inl ⟨(List.cons.inj h).1,⟨j,(List.cons.inj h).2⟩,g⟩
    | succ i =>
      rw [List.replicate_succ,List.cons_append] at h
      exact Or.inr ⟨(List.cons.inj h).1,i,⟨j,(List.cons.inj h).2⟩,g⟩
  · rintro (⟨rfl,⟨j,rfl⟩,g⟩ | ⟨rfl,i,⟨j,rfl⟩,g⟩)
    · exact ⟨0,⟨j,rfl⟩,g⟩
    · exact ⟨i+1,⟨j,by rw [List.replicate_succ,List.cons_append]⟩,g⟩

theorem point_reg (f g : A → Bool) (b : Bool) :
    Reg (fun w => Point (w.map f) (w.map g) b) := by
  let e := fun w : List A => (Zeros (w.map g), Point (w.map f) (w.map g) b)
  refine ⟨Prop × Prop, .prod .truth .truth, e, ?_,
    fun _ _ he => Iff.of_eq (Prod.mk.inj he).2⟩
  intro a u v he
  obtain ⟨h,j⟩ := Prod.mk.inj he
  simp only [e, List.map_cons, zeros_cons, point_cons, h, j]

theorem point_bundle {n : Nat} {hn : 0 < n} {x y : List Bool} {b : Bool}
    (hy : y.length = n) :
    (∃ i : Fin n, Mark y i.val ∧
       (Net.bundle n hn).Mono (fun j => readBit x j.val) i b) ↔ Point x y b := by
  constructor
  · rintro ⟨i,h,g⟩
    exact ⟨i.val,h,Net.bundle_mono.mp g⟩
  · rintro ⟨i,h,g⟩
    exact ⟨⟨i,by rw [← hy]; exact h.lt⟩,h,Net.bundle_mono.mpr g⟩

def seeds (i : Nat) := base (i+1) (Nat.succ_pos _)

theorem seeds_sep : Separated seeds := by
  constructor <;> intro i j x h g
  · exact Nat.succ.inj (((seeds i).lenL x h).symm.trans ((seeds j).lenL x g))
  · exact Nat.succ.inj (((seeds i).lenR x h).symm.trans ((seeds j).lenR x g))

theorem seeds_reg : RegularCharts seeds := by
  constructor
  · apply (Reg.nil.neg (A := Bool × Bool)).congr
    intro w
    constructor
    · intro h
      cases w with
      | nil => exact False.elim (h rfl)
      | cons a w =>
        exact ⟨w.length,by simp [seeds,base,Frame.matching,Frame.Fits,tapeX,tapeY]⟩
    · rintro ⟨i,h⟩ rfl
      exact Frame.matching_ne h
  · intro b
    apply (point_reg Prod.fst Prod.snd b).congr
    intro w
    constructor
    · intro h
      cases w with
      | nil =>
        obtain ⟨i,hm,_⟩ := h
        exact False.elim (Nat.not_lt_zero _ hm.lt)
      | cons a w =>
        have hy : (tapeY (a::w)).length = w.length+1 := by simp [tapeY]
        refine ⟨w.length, ⟨by simp [seeds,base,tapeX],hy⟩, ?_⟩
        exact (point_bundle (hn := Nat.succ_pos _) hy).mpr h
    · rintro ⟨i,⟨_,hy⟩,g⟩
      exact (point_bundle (n := i+1) (hn := Nat.succ_pos _) hy).mp g

/-- Both words carry a start track, and the next column of Bob's header
is the single choice track. The remaining columns carry the child data. -/
def Starts (w : PairWord (NewX X) (LY Y)) :=
  Head true (flags (tapeX w)) ∧ Head true (flags (tapeY w))

theorem starts_reg : Reg (@Starts X Y) := by
  let f := fun a : NewX X × LY Y => a.1.1
  let g := fun a : NewX X × LY Y => a.2.1
  exact ((head_reg f true).inter (head_reg g true)).congr
    (fun w => by simp only [Starts,flags,tapeX,tapeY,List.map_map]; rfl)

theorem fresh_reg (b : Bool) :
    Reg (fun w : PairWord (NewX X) (LY Y) => Head b (fresh (tapeY w))) := by
  exact (head_reg (fun a : NewX X × LY Y => a.2.2.1) b).congr
    (fun w => by simp only [fresh,flags,payload,tapeY,List.map_map]; rfl)

theorem color_reg (b : Bool) :
    Reg (fun w : PairWord (NewX X) (LY Y) => readBit (fresh (tapeX w)) 0 = b) := by
  exact (read_reg (fun a : NewX X × LY Y => a.1.2.1) b).congr
    (fun w => by simp only [fresh,flags,payload,tapeX,List.map_map]; rfl)

theorem bundle_reg (b : Bool) :
    Reg (fun w : PairWord (NewX X) (RY Y) =>
      Point (fresh (tapeX w)) (flags (old (tapeY w))) b) := by
  exact (point_reg (fun a : NewX X × RY Y => a.1.2.1) (fun a => a.2.2.2.1) b).congr
    (fun w => by simp only [fresh,old,flags,payload,tapeX,tapeY,List.map_map]; rfl)

def childL (a : NewX X × LY Y) : X × Y := (a.1.2.2,a.2.2.2)
def childR (a : NewX X × RY Y) : X × Y := (a.1.2.2,a.2.2.2.2)

theorem childL_tapes (w : PairWord (NewX X) (LY Y)) :
    tapeX (w.map childL) = old (tapeX w) ∧ tapeY (w.map childL) = old (tapeY w) := by
  simp only [tapeX,tapeY,old,payload,List.map_map]
  exact ⟨rfl,rfl⟩

theorem childR_tapes (w : PairWord (NewX X) (RY Y)) :
    tapeX (w.map childR) = old (tapeX w) ∧ tapeY (w.map childR) = payload (old (tapeY w)) := by
  simp only [tapeX,tapeY,old,payload,List.map_map]
  exact ⟨rfl,rfl⟩

end FirstBatch.II
