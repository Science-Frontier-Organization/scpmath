import FirstBatch.II.Exact

/-! # Synchronous regularity of the conflict relation. -/

namespace FirstBatch.II
variable {A B X Y I S : Type}

def Projection (P : Lang (A × B)) (x : List A) :=
  ∃ z, List.map Prod.fst z = x ∧ P z

def Possibilities (e : List (A × B) → S) (x : List A) (s : S) :=
  ∃ z, List.map Prod.fst z = x ∧ e z = s

theorem Reg.project {P : Lang (A × B)} (h : Reg P) : Reg (Projection P) := by
  obtain ⟨S,hs,e,hg,hp⟩ := h
  have next : ∀ a u v, Possibilities e u = Possibilities e v → ∀ s,
      Possibilities e (a::u) s → Possibilities e (a::v) s := by
    rintro a u v h s ⟨z,hz,rfl⟩
    cases z with
    | nil => cases hz
    | cons c z =>
      obtain ⟨rfl,hu⟩ := List.cons.inj hz
      have hx : Possibilities e u (e z) := ⟨z,hu,rfl⟩
      rw [h] at hx
      obtain ⟨z',g,d⟩ := hx
      exact ⟨c::z',by rw [List.map_cons,g],hg c _ _ d⟩
  have acc : ∀ u v, Possibilities e u = Possibilities e v → Projection P u → Projection P v := by
    rintro u v h ⟨z,hz,j⟩
    have hx : Possibilities e u (e z) := ⟨z,hz,rfl⟩
    rw [h] at hx
    obtain ⟨z',g,d⟩ := hx
    exact ⟨z',g,(hp _ _ d).mpr j⟩
  exact ⟨S → Prop,.fn hs .truth,Possibilities e,
    fun a u v h => funext fun s => propext ⟨next a u v h s,next a v u h.symm s⟩,
    fun u v h => ⟨acc u v h,acc v u h.symm⟩⟩

theorem projection_iff {P : Lang (A × B)} {w : List A} :
    Projection P w ↔ ∃ y : List B, y.length = w.length ∧ P (w.zip y) := by
  constructor
  · rintro ⟨z,rfl,h⟩
    refine ⟨z.map Prod.snd,by simp,?_⟩
    rw [List.zip_map']
    simpa using h
  · rintro ⟨y,g,h⟩
    exact ⟨_,List.map_fst_zip (Nat.le_of_eq g.symm),h⟩

def witness (F : I → Chart X Y) (z : List ((X × X) × Y)) :=
  ∃ b c, (∃ i, (F i).Test (tapeX (tapeX z)) (tapeY z) b) ∧
    (∃ i, (F i).Test (tapeY (tapeX z)) (tapeY z) c) ∧ b ≠ c

theorem RegularCharts.witnessReg {F : I → Chart X Y} (h : RegularCharts F) :
    Reg (witness F) := by
  let l := fun a : (X × X) × Y => (a.1.1,a.2)
  let r := fun a : (X × X) × Y => (a.1.2,a.2)
  have first : ∀ b, Reg (fun z => ∃ i, (F i).Test (tapeX (tapeX z)) (tapeY z) b) :=
    fun b => ((h.2 b).pull l).congr (fun _ => by
      simp only [Answers,UnionLang,Chart.ok,tapeX,tapeY,List.map_map]; rfl)
  have second : ∀ b, Reg (fun z => ∃ i, (F i).Test (tapeY (tapeX z)) (tapeY z) b) :=
    fun b => ((h.2 b).pull r).congr (fun _ => by
      simp only [Answers,UnionLang,Chart.ok,tapeX,tapeY,List.map_map]; rfl)
  apply (((first true).inter (second false)).union ((first false).inter (second true))).congr
  intro z
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact ⟨true,false,a,b,by decide⟩
    · exact ⟨false,true,a,b,by decide⟩
  · rintro ⟨b,c,u,v,g⟩
    cases b <;> cases c
    · exact False.elim (g rfl)
    · exact Or.inr ⟨u,v⟩
    · exact Or.inl ⟨u,v⟩
    · exact False.elim (g rfl)

/-- A single machine for all the length-n edge sets. -/
theorem RegularCharts.edgeMachine {F : I → Chart X Y} (h : RegularCharts F) :
    ∃ M : Machine (X × X) Prop, ∀ n (x x' : Word X n),
      M.eval (x.val.zip x'.val) ↔ Conflict (wordTask F n) x x' := by
  obtain ⟨M,hm⟩ := h.witnessReg.project.machine
  refine ⟨M,?_⟩
  intro n x x'
  rw [hm,projection_iff]
  have len : (x.val.zip x'.val).length = n := by simp [x.property,x'.property]
  have e := x.property.trans x'.property.symm
  have aux : ∀ y : List Y, y.length = n →
      (witness F ((x.val.zip x'.val).zip y) ↔
        ∃ b c, (∃ i, (F i).Test x.val y b) ∧ (∃ i, (F i).Test x'.val y c) ∧ b ≠ c) := by
    intro y hy
    have g := len.trans hy.symm
    simp only [witness,tapeX,tapeY,List.map_fst_zip (Nat.le_of_eq g),
      List.map_snd_zip (Nat.le_of_eq g.symm),List.map_fst_zip (Nat.le_of_eq e),
      List.map_snd_zip (Nat.le_of_eq e.symm)]
  rw [len]
  constructor
  · rintro ⟨y,hy,g⟩
    exact ⟨⟨y,hy⟩,(aux y hy).mp g⟩
  · rintro ⟨y,g⟩
    exact ⟨y.val,y.property,(aux y.val y.property).mpr g⟩

end FirstBatch.II
