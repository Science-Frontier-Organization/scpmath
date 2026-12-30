import FirstBatch.II.Series

/-! # Every recursive path is a directed path, and every directed path is represented -/

namespace FirstBatch.II.Net

/-- The physical edges keep their original identities. The edge lists give a
bijection onto all terminal walks, all of which are vertex-simple. -/
structure Realization (N : Net) where
  finite : Finite N.Edge
  drawing : Diagram N.Edge
  trace : N.Path → List N.Edge
  forward : ∀ p, drawing.Accept (trace p)
  complete : ∀ l, drawing.Accept l → ∃ p, trace p = l
  distinguish : Function.Injective trace
  incidence : ∀ p e, N.Uses p e ↔ e ∈ trace p

namespace Realization

variable {A B : Net} (a : Realization A) (b : Realization B)

def wires (n : ℕ) : Diagram (Fin n) where
  I := Empty
  fin := inferInstance
  graph := ⟨fun _ => src,fun _ => dst⟩
  rank := fun x => match x with
    | .inl false => 0
    | .inl true => 1
    | .inr e => nomatch e
  first := rfl
  last := rfl
  bounds := by
    rintro ((_ | _)|e)
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · cases e
  step := fun _ => zero_lt_one

def bundle (n : ℕ) (hn : 0 < n) : Realization (Net.bundle n hn) where
  finite := inferInstanceAs (Finite (Fin n))
  drawing := wires n
  trace p := [p]
  forward p := .cons trivial (.nil _)
  complete := by
    rintro (_|⟨e,_|⟨f,l⟩⟩) h
    · exact ((wires n).nonempty h rfl).elim
    · exact ⟨e,rfl⟩
    · exact (terminals (Arcs.trip_cons.mp (Arcs.trip_cons.mp h).2).1.symm).elim
  distinguish := by intro p q h; exact (List.cons.inj h).1
  incidence p e := by
    change p = e ↔ e ∈ [p]
    rw [List.mem_singleton,eq_comm]

lemma trace_nonempty (p : A.Path) : a.trace p ≠ [] := a.drawing.nonempty (a.forward p)

lemma first_projection {E F : Type} (u : List E) (v : List F) :
    (u.map Sum.inl ++ v.map Sum.inr).filterMap Sum.getLeft? = u := by
  rw [List.filterMap_append,List.filterMap_map,List.filterMap_map]
  change List.filterMap some u ++ v.filterMap (fun _ => none) = u
  rw [List.filterMap_some]
  induction v with
  | nil => simp
  | cons _ v ih => exact ih

lemma second_projection {E F : Type} (u : List E) (v : List F) :
    (u.map Sum.inl ++ v.map Sum.inr).filterMap Sum.getRight? = v := by
  rw [List.filterMap_append,List.filterMap_map,List.filterMap_map]
  change u.filterMap (fun _ => none) ++ List.filterMap some v = v
  rw [List.filterMap_some]
  induction u with
  | nil => simp
  | cons _ u ih => exact ih

lemma trace_cross (p : A.Path) (q : B.Path) :
    (a.trace p).map Sum.inl ≠ (b.trace q).map Sum.inr := by
  intro h
  have hi := first_projection (a.trace p) ([] : List B.Edge)
  rw [h,List.map_nil,List.append_nil] at hi
  exact a.trace_nonempty p (hi.symm.trans (first_projection [] (b.trace q)))

def parallelTrace : A.Path ⊕ B.Path → List (A.Edge ⊕ B.Edge)
  | .inl p => (a.trace p).map Sum.inl
  | .inr q => (b.trace q).map Sum.inr

def parallel : Realization (A.parallel B) where
  finite := by
    letI := a.finite
    letI := b.finite
    exact inferInstanceAs (Finite (A.Edge ⊕ B.Edge))
  drawing := a.drawing.parallel b.drawing
  trace := a.parallelTrace b
  forward := by
    rintro (p|q) <;> apply (a.drawing.parallel_iff _ _).mpr
    · exact Or.inl ⟨_,a.forward p,rfl⟩
    · exact Or.inr ⟨_,b.forward q,rfl⟩
  complete := by
    intro l hl
    rcases (a.drawing.parallel_iff _ _).mp hl with ⟨m,h,rfl⟩|⟨m,h,rfl⟩
    · obtain ⟨p,rfl⟩ := a.complete m h
      exact ⟨.inl p,rfl⟩
    · obtain ⟨p,rfl⟩ := b.complete m h
      exact ⟨.inr p,rfl⟩
  distinguish := by
    rintro (p|p) (q|q) h
    · exact congrArg Sum.inl (a.distinguish ((List.map_injective_iff.mpr Sum.inl_injective) h))
    · exact (a.trace_cross b p q h).elim
    · exact (a.trace_cross b q p h.symm).elim
    · exact congrArg Sum.inr (b.distinguish ((List.map_injective_iff.mpr Sum.inr_injective) h))
  incidence := by
    change ∀ p e, parUses A B p e ↔ e ∈ a.parallelTrace b p
    rintro (p|q) (e|f) <;>
      simp [parUses,parallelTrace,List.mem_map,← a.incidence,← b.incidence]

noncomputable def series : Realization (A.series B) where
  finite := by
    letI := a.finite
    letI := b.finite
    exact inferInstanceAs (Finite (A.Edge ⊕ B.Edge))
  drawing := a.drawing.series b.drawing
  trace p := (a.trace p.1).map Sum.inl ++ (b.trace p.2).map Sum.inr
  forward p := (a.drawing.series_iff b.drawing _).mpr
    ⟨_,_,a.forward p.1,b.forward p.2,rfl⟩
  complete := by
    intro l hl
    obtain ⟨m,n,hm,hn,rfl⟩ := (a.drawing.series_iff _ _).mp hl
    obtain ⟨p,rfl⟩ := a.complete m hm
    obtain ⟨q,rfl⟩ := b.complete n hn
    exact ⟨(p,q),rfl⟩
  distinguish := by
    rintro ⟨p,r⟩ ⟨q,s⟩ h
    have h₁ := congrArg (List.filterMap Sum.getLeft?) h
    have h₂ := congrArg (List.filterMap Sum.getRight?) h
    exact Prod.ext (a.distinguish ((first_projection (a.trace p) (b.trace r)).symm.trans
      (h₁.trans (first_projection (a.trace q) (b.trace s)))))
      (b.distinguish ((second_projection (a.trace p) (b.trace r)).symm.trans
        (h₂.trans (second_projection (a.trace q) (b.trace s)))))
  incidence := by
    change ∀ p e, serUses A B p e ↔
      e ∈ (a.trace p.1).map Sum.inl ++ (b.trace p.2).map Sum.inr
    rintro ⟨p,q⟩ (e|f) <;>
      simp [serUses,List.mem_map,← a.incidence,← b.incidence]

end Realization
end FirstBatch.II.Net
