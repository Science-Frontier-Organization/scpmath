import FirstBatch.II.Conflict
import FirstBatch.II.CodeReg
import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Max

/-!
# Total functions, part I

A total automaton's equal-row relation is regular, as is the language of
least representatives. Its length counts give exactly the number of
distinct rows and the minimum size of a deterministic message alphabet.
-/

namespace FirstBatch.II
variable {X Y M O : Type} {n : ℕ}

abbrev Accepted (P : Lang X) (n : ℕ) := { x : Word X n // P x.val }
noncomputable def countAt (P : Lang X) (n : ℕ) := Nat.card (Accepted P n)

theorem Machine.reg (A : Machine X O) (test : O → Prop) :
    Reg (fun w => test (A.eval w)) := by
  let e := fun w : List X => fun q => w.foldl A.step q
  apply Reg.ofFinite e
  · intro a u v h
    exact funext fun q => congrFun h (A.step q a)
  · intro u v h
    exact Iff.of_eq (congrArg (test ∘ A.out) (congrFun h A.start))

namespace Total
variable (A : Machine (X × Y) Bool)

def row {n : ℕ} (x : Word X n) (y : Word Y n) := A.eval (x.val.zip y.val)
def task (n : ℕ) : Task (Word X n) (Word Y n) := fun x y b => row A x y = b

def different (w : List ((X × X) × Y)) :=
  A.eval (w.map fun a => (a.1.1,a.2)) ≠ A.eval (w.map fun a => (a.1.2,a.2))

def equalRows := fun w => ¬ Projection (different A) w

theorem reg_equal : Reg (equalRows A) := by
  have a := (A.reg (fun b => b = true)).pull (fun x : (X × X) × Y => (x.1.1,x.2))
  have b := (A.reg (fun b => b = true)).pull (fun x : (X × X) × Y => (x.1.2,x.2))
  apply Reg.neg
  apply Reg.project
  apply ((a.inter b.neg).union (a.neg.inter b)).congr
  intro w
  unfold different
  cases A.eval (w.map fun a => (a.1.1,a.2)) <;>
    cases A.eval (w.map fun a => (a.1.2,a.2)) <;> simp_all

theorem rows_iff (x x' : Word X n) :
    equalRows A (x.val.zip x'.val) ↔ row A x = row A x' := by
  let z := x.val.zip x'.val
  have hl : z.length = n := by simp [z,x.property,x'.property]
  have hx := x.property.trans x'.property.symm
  have g : ∀ y : Word Y n,
      different A (z.zip y.val) ↔ row A x y ≠ row A x' y := by
    intro y
    have he := hl.trans y.property.symm
    have first : (z.zip y.val).map (fun a => (a.1.1,a.2)) = x.val.zip y.val := by
      apply List.zip_of_prod
      · change ((z.zip y.val).map fun a => (a.1.1,a.2)).map Prod.fst = x.val
        have g := congrArg (List.map Prod.fst) (List.map_fst_zip he.le)
        rw [List.map_map] at g
        rw [List.map_map]
        exact g.trans (List.map_fst_zip hx.le)
      · rw [List.map_map]; exact List.map_snd_zip he.ge
    have second : (z.zip y.val).map (fun a => (a.1.2,a.2)) = x'.val.zip y.val := by
      apply List.zip_of_prod
      · have g := congrArg (List.map Prod.snd) (List.map_fst_zip he.le)
        rw [List.map_map] at g
        rw [List.map_map]
        exact g.trans (List.map_snd_zip hx.ge)
      · rw [List.map_map]; exact List.map_snd_zip he.ge
    unfold different
    rw [first,second]
    rfl
  unfold equalRows
  rw [projection_iff,hl]
  constructor
  · intro h
    funext y
    exact Classical.byContradiction fun ne => h ⟨y.val,y.property,(g y).mpr ne⟩
  · rintro e ⟨y,hy,h⟩
    exact (g ⟨y,hy⟩).mp h (congrFun e _)

variable [LinearOrder X]

def canonical (w : List X) := ¬ Projection
  (fun z => tapeY z < tapeX z ∧ equalRows A z) w

theorem canonical_reg : Reg (canonical A) := by
  have h : Reg (fun z : PairWord X X => tapeY z < tapeX z) := by
    apply Reg.self
    intro a u v h
    simp only [tapeX,tapeY,List.map_cons,List.cons_lt_cons_iff] at *
    rw [h]
  exact (h.inter (reg_equal A)).project.neg

theorem canonical_iff (x : Word X n) :
    canonical A x.val ↔ ∀ z : Word X n, row A x = row A z → ¬ z.val < x.val := by
  unfold canonical
  rw [projection_iff,x.property]
  constructor
  · intro h z he hz
    have g := x.property.trans z.property.symm
    exact h ⟨z.val,z.property,by
      simp only [tapeY,tapeX,List.map_fst_zip g.le,List.map_snd_zip g.ge]
      exact ⟨hz,(rows_iff _ _ _).mpr he⟩⟩
  · rintro h ⟨y,hy,hlt,he⟩
    let z : Word X n := ⟨y,hy⟩
    have g := x.property.trans hy.symm
    simp only [tapeY,tapeX,List.map_fst_zip g.le,List.map_snd_zip g.ge] at hlt
    exact h z ((rows_iff _ _ _).mp he) hlt

theorem canonical_unique (x z : Accepted (canonical A) n) (e : row A x.val = row A z.val) :
    x = z := by
  apply Subtype.ext
  apply Subtype.ext
  exact le_antisymm (not_lt.mp ((canonical_iff A _).mp x.2 z.val e))
    (not_lt.mp ((canonical_iff A _).mp z.2 x.val e.symm))

theorem canonical_exists [Finite X] (x : Word X n) :
    ∃ z : Accepted (canonical A) n, row A x = row A z.val := by
  classical
  letI := Fintype.ofFinite (Word X n)
  let s := Finset.univ.filter (fun z : Word X n => row A x = row A z)
  have hx : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  obtain ⟨z,hz,lo⟩ := s.exists_min_image (fun z => z.val) ⟨x,hx⟩
  have he := (Finset.mem_filter.mp hz).2
  have hc : canonical A z.val := by
    apply (canonical_iff _ _).mpr
    intro u hu
    exact not_lt_of_ge (lo u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans hu⟩))
  exact ⟨⟨z,hc⟩,he⟩

theorem row_count [Finite X] (n : ℕ) :
    countAt (canonical A) n = Nat.card (Set.range (row A (n := n))) := by
  let f := fun z : Accepted (canonical A) n =>
    (⟨row A z.val,z.val,rfl⟩ : Set.range (row A (n := n)))
  have inj : Function.Injective f := fun _ _ h => canonical_unique _ _ _ (congrArg Subtype.val h)
  have sur : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨z,e⟩ := canonical_exists A x
    exact ⟨z,Subtype.ext e.symm⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)

theorem exact_iff [Finite X] [Finite M] :
    Exact (task A n) M ↔ countAt (canonical A) n ≤ Nat.card M := by
  constructor
  · rintro ⟨a,d,h⟩
    refine Nat.card_le_card_of_injective (fun z : Accepted (canonical A) n => a z.val) ?_
    intro z w e
    apply canonical_unique
    funext y
    exact (h z.val y _ rfl).symm.trans
      ((congrArg (fun m => d m y) e).trans (h w.val y _ rfl))
  · intro h
    classical
    letI := Fintype.ofFinite (Accepted (canonical A) n)
    letI := Fintype.ofFinite M
    unfold countAt at h
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    refine Exact.change_alphabet (M := Accepted (canonical A) n) ?_ f
    refine ⟨fun x => Classical.choose (canonical_exists A x),fun z => row A z.val,?_⟩
    intro x y b g
    exact (congrFun (Classical.choose_spec (canonical_exists A x)) y).symm.trans g

end Total

/-- Three partial rows suffice to witness failure of transitivity. -/
theorem partial_failure :
    ∃ (F : Task (Option Bool) Unit) (x y z : Option Bool), Functional F ∧
      ¬ Conflict F x y ∧ ¬ Conflict F y z ∧ Conflict F x z := by
  let F : Task (Option Bool) Unit := fun x _ b => x = some b
  refine ⟨F,some false,none,some true,?_,?_,?_,?_⟩
  · exact fun _ _ _ _ h g => Option.some.inj (h.symm.trans g)
  · rintro ⟨_,_,_,_,h,_⟩
    cases h
  · rintro ⟨_,_,_,h,_⟩
    cases h
  · exact ⟨(),false,true,rfl,rfl,by decide⟩

end FirstBatch.II
