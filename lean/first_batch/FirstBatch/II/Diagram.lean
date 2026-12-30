import FirstBatch.II.PathQueries
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Directed networks with distinguished terminals and strictly increasing ranks -/

namespace FirstBatch.II

namespace Arcs

variable {V W E F : Type} {G : Arcs V E} {H : Arcs W F}
    {s u v t : V} {l m : List E}

abbrev Trip (G : Arcs V E) := G.Walk (fun _ => True)

lemma trip_nil : G.Trip s t [] ↔ s = t := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil _

lemma trip_cons {e : E} :
    G.Trip s t (e::l) ↔ s = G.tail e ∧ G.Trip (G.head e) t l := by
  constructor
  · intro h
    cases h with | cons _ h => exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact .cons trivial h

lemma trip_append (a : G.Trip s u l) (b : G.Trip u t m) : G.Trip s t (l ++ m) := by
  induction a with
  | nil _ => exact b
  | cons _ _ ih => exact .cons trivial (ih b)

lemma trip_rank (r : V → ℝ) (hr : ∀ e, r (G.tail e) < r (G.head e))
    (h : G.Trip s t l) (v : V) (hv : v ∈ l.map G.head) : r s < r v := by
  induction h with
  | nil _ => cases hv
  | @cons e _ _ _ _ ih =>
    rcases List.mem_cons.mp hv with rfl|hm
    · exact hr e
    · exact (hr e).trans (ih hm)

lemma trip_simple (r : V → ℝ) (hr : ∀ e, r (G.tail e) < r (G.head e))
    (h : G.Trip s t l) : G.Simple s l := by
  induction h with
  | nil _ => simp [Simple]
  | @cons e v l _ h ih =>
    exact List.nodup_cons.mpr ⟨fun h' => (lt_irrefl _)
      (trip_rank r hr (trip_cons.mpr ⟨rfl,h⟩) _ h'),ih⟩

/-- A relabelling of vertices and edges preserving both endpoint maps. -/
structure Lift (G : Arcs V E) (H : Arcs W F) (φ : V → W) (ι : E → F) : Prop where
  inj : Function.Injective φ
  tail : ∀ e, H.tail (ι e) = φ (G.tail e)
  head : ∀ e, H.head (ι e) = φ (G.head e)

namespace Lift
variable {φ : V → W} {ι : E → F} (h : Lift G H φ ι)

include h

lemma forward (p : G.Trip s t l) : H.Trip (φ s) (φ t) (l.map ι) := by
  induction p with
  | nil _ => exact .nil _
  | @cons e _ _ _ _ ih =>
    rw [List.map_cons,trip_cons,h.tail,h.head]
    exact ⟨rfl,ih⟩

/-- If a path cannot leave the current copy, project it back into that copy. -/
lemma back {l : List F} (closed : ∀ e i, φ (G.head e) = H.tail i → ∃ j, i = ι j)
    (start : ∀ i, φ s = H.tail i → ∃ j, i = ι j)
    (p : H.Trip (φ s) (φ t) l) :
    ∃ m, G.Trip s t m ∧ l = m.map ι := by
  induction l generalizing s with
  | nil => exact ⟨[],trip_nil.mpr (h.inj (trip_nil.mp p)),rfl⟩
  | cons i l ih =>
    obtain ⟨a,b⟩ := trip_cons.mp p
    obtain ⟨j,rfl⟩ := start _ a
    rw [h.tail] at a
    rw [h.head] at b
    obtain ⟨m,hm,rfl⟩ := ih (closed j) b
    exact ⟨j::m,trip_cons.mpr ⟨h.inj a,hm⟩,rfl⟩

/-- In a parallel join the first edge fixes the child for the whole path. -/
lemma from_first {i : E} {l : List F}
    (closed : ∀ e j, φ (G.head e) = H.tail j → ∃ k, j = ι k)
    (p : H.Trip (φ s) (φ t) (ι i :: l)) :
    ∃ m, G.Trip s t m ∧ ι i :: l = m.map ι := by
  rw [trip_cons,h.tail,h.head] at p
  obtain ⟨m,hm,rfl⟩ := h.back closed (closed i) p.2
  exact ⟨i::m,trip_cons.mpr ⟨h.inj p.1,hm⟩,rfl⟩

/-- The first copy in a series join may be left only at the junction. -/
lemma split {l : List F} {z : W}
    (exit : ∀ v i, φ v = H.tail i → v = t ∨ ∃ j, i = ι j)
    (outside : ∀ v, φ v ≠ z) (p : H.Trip (φ s) z l) :
    ∃ m k, G.Trip s t m ∧ H.Trip (φ t) z k ∧ l = m.map ι ++ k := by
  induction l generalizing s with
  | nil => exact (outside _ (trip_nil.mp p)).elim
  | cons i l ih =>
    obtain ⟨a,b⟩ := trip_cons.mp p
    rcases exit _ _ a with rfl|⟨j,rfl⟩
    · exact ⟨[],i::l,.nil _,p,rfl⟩
    · rw [h.tail] at a
      rw [h.head] at b
      obtain ⟨m,k,hm,hk,rfl⟩ := ih b
      exact ⟨j::m,k,trip_cons.mpr ⟨h.inj a,hm⟩,hk,rfl⟩

end Lift
end Arcs

abbrev Pin (I : Type) := Bool ⊕ I

def src {I : Type} : Pin I := .inl false
def dst {I : Type} : Pin I := .inl true

theorem terminals {I : Type} : (src : Pin I) ≠ dst := by simp [src,dst]

/-- I indexes just the internal vertices. The rank is an acyclicity certificate. -/
structure Diagram (E : Type) where
  I : Type
  fin : Finite I
  graph : Arcs (Pin I) E
  rank : Pin I → ℝ
  first : rank src = 0
  last : rank dst = 1
  bounds : ∀ v, 0 ≤ rank v ∧ rank v ≤ 1
  step : ∀ e, rank (graph.tail e) < rank (graph.head e)

namespace Diagram
variable {E : Type} (D : Diagram E)

attribute [instance] fin

abbrev Accept (l : List E) := D.graph.Trip src dst l

theorem simple {l : List E} (h : D.Accept l) : D.graph.Simple src l :=
  Arcs.trip_simple D.rank D.step h

theorem no_into_source (e : E) : D.graph.head e ≠ src := by
  intro h
  have u := D.step e
  rw [h,D.first] at u
  exact not_le_of_gt u (D.bounds _).1

theorem no_out_of_sink (e : E) : D.graph.tail e ≠ dst := by
  intro h
  have u := D.step e
  rw [h,D.last] at u
  exact not_le_of_gt u (D.bounds _).2

theorem nonempty {l : List E} (h : D.Accept l) : l ≠ [] := by
  rintro rfl
  exact terminals (Arcs.trip_nil.mp h)

end Diagram

end FirstBatch.II
