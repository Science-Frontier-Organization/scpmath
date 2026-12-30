import FirstBatch.II.PathQueries
import FirstBatch.II.Domain
import Mathlib.Data.List.Lex

/-!
# The choices in Lemma 2 and Proposition 5

Bob scans a directed path from its source and uses the first edge in the
fixed cut. On disclosure of a nonempty domain, both parties use its least
word in the lexicographic order induced by the same fixed alphabet order.
-/

namespace FirstBatch.II
open Finset
open scoped Classical
noncomputable section

namespace Network
variable (G : Network) {C : Finset G.E}

/-- The scan inspects edges in path order, independently of the cut's numbering. -/
def firstEdge? (C : Finset G.E) (p : G.Routes) : Option G.E :=
  p.val.find? fun e => decide (e ∈ C)

theorem firstEdge?_none (p : G.Routes) :
    G.firstEdge? C p = none ↔ ∀ e ∈ p.val, e ∉ C := by
  simp [firstEdge?, List.find?_eq_none]

theorem firstEdge?_some (p : G.Routes) (e : G.E) :
    G.firstEdge? C p = some e ↔ e ∈ C ∧
      ∃ u v, p.val = u ++ e :: v ∧ ∀ a ∈ u, a ∉ C := by
  simp [firstEdge?, List.find?_eq_some_iff_append]

lemma found (h : G.IsCut C) (p : G.Routes) : (G.firstEdge? C p).isSome := by
  obtain ⟨e,he,hp⟩ := h p
  exact Option.isSome_iff_ne_none.mpr fun g => (G.firstEdge?_none p).mp g e hp he

/-- Return the position of the first encountered edge in Alice's fixed cut list. -/
def firstCut (h : G.IsCut C) (p : G.Routes) : Fin C.card :=
  (G.enumerate C).symm ⟨(G.firstEdge? C p).get (G.found h p),
    ((G.firstEdge?_some p _).mp (Option.some_get (G.found h p)).symm).1⟩

theorem firstCut_spec (h : G.IsCut C) (p : G.Routes) :
    let e := (G.enumerate C (G.firstCut h p)).val
    e ∈ C ∧ ∃ u v, p.val = u ++ e :: v ∧ ∀ a ∈ u, a ∉ C := by
  apply (G.firstEdge?_some p _).mp
  rw [firstCut, Equiv.apply_symm_apply]
  exact (Option.some_get (G.found h p)).symm

theorem firstCut_read (h : G.IsCut C) (p : G.Routes) (c : G.E → Bool) (b : Bool)
    (mono : ∀ e ∈ p.val, c e = b) :
    c (G.enumerate C (G.firstCut h p)).val = b := by
  obtain ⟨u,v,e,_⟩ := (G.firstCut_spec h p).2
  apply mono
  rw [e]
  simp

/-- The two maps of the forward reduction. Nothing is sent after the cut colors
except the padding needed for the largest minimum cut of the family. -/
def cutWord (K : ℕ) (c : G.E → Bool) : Bits K :=
  pad (fun i : Fin G.cutValue => c (G.enumerate G.chosenCut i).val)

def firstRequest {K : ℕ} (hK : G.cutValue ≤ K) (p : G.Routes) : Fin K :=
  (G.firstCut G.cut_spec.1 p).castLE hK

theorem cutWord_read {K : ℕ} (hK : G.cutValue ≤ K) (p : G.Routes) (c : G.E → Bool)
    (b : Bool) (mono : ∀ e ∈ p.val, c e = b) :
    G.cutWord K c (G.firstRequest hK p) = b :=
  (pad_cast hK _ _).trans (G.firstCut_read G.cut_spec.1 p c b mono)

/-- Lemma 2 with the first-hit protocol exhibited at the maximizing cut value. -/
theorem path_queries_first {I : Type} [Finite I] [Nonempty I] (H : I → Network) :
    ∃ K, IsGreatest (Set.range (fun i => (H i).cutValue)) K ∧
      (∃ h : ∀ i, (H i).cutValue ≤ K, ∀ x y b, queries H x y b →
        indexTask K ((H x.1).cutWord K x.2) ((H y.1).firstRequest (h y.1) y.2) b) ∧
      SameCost (queries H) (indexTask K) := by
  obtain ⟨K,hK,_,back⟩ := path_queries H
  have h : ∀ i, (H i).cutValue ≤ K := fun i => hK.2 ⟨i,rfl⟩
  have forward : ∀ x y b, queries H x y b →
      indexTask K ((H x.1).cutWord K x.2) ((H y.1).firstRequest (h y.1) y.2) b := by
    rintro _ _ b ⟨i,c,p,rfl,rfl,mono⟩
    exact (H i).cutWord_read (h i) p c b mono
  exact ⟨K,hK,⟨h,forward⟩,
    ⟨fun x => (H x.1).cutWord K x.2,fun y => (H y.1).firstRequest (h y.1) y.2,forward⟩,back⟩

end Network

namespace Hybrid
variable {X Y : Type} [Finite Y] [LinearOrder Y] {n : ℕ}

private def pool (D : Word Y n → Prop) : Finset (Word Y n) :=
  letI := Fintype.ofFinite (Word Y n)
  univ.filter D

omit [LinearOrder Y] in
private lemma mem_pool {D : Word Y n → Prop} {y : Word Y n} : y ∈ pool D ↔ D y := by
  simp [pool]

/-- All words have length n. The subtype order is the lexicographic order
on their lists of letters. The empty domain needs no default word. -/
def firstQuery (D : Word Y n → Prop) : Option (Word Y n) :=
  if h : (pool D).Nonempty then some ((pool D).min' h) else none

theorem firstQuery_none (D : Word Y n → Prop) :
    firstQuery D = none ↔ ∀ y, ¬ D y := by
  simp [firstQuery,Finset.Nonempty,mem_pool]

theorem firstQuery_some (D : Word Y n → Prop) (y : Word Y n) :
    firstQuery D = some y ↔ D y ∧ ∀ z, D z → y.val ≤ z.val := by
  rw [firstQuery]
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨mem_pool.mp ((pool D).min'_mem h),
        fun z hz => (pool D).min'_le z (mem_pool.mpr hz)⟩
    · rintro ⟨hy,le⟩
      exact le_antisymm ((pool D).min'_le y (mem_pool.mpr hy))
        (le _ (mem_pool.mp ((pool D).min'_mem h)))
  · exact iff_of_false (by simp) (fun g => h ⟨y,mem_pool.mpr g.1⟩)

variable (F : Task X (Word Y n)) (mix : Word Y n → Word Y n → Word Y n → Prop)

/-- Alice sends the answer to the reference query. -/
def lexSend (x : X) : Bits 1 := fun _ =>
  match firstQuery (domain F x) with
  | none => false
  | some y => decide (F x y true)

/-- Bob recomputes the reference query using the disclosed domain alone.
He tests membership of a splice and flips the message on failure. -/
def lexDecode (m : Bits 1) (z : (Word Y n → Prop) × Word Y n) : Bool :=
  match firstQuery z.1 with
  | none => false
  | some y => if ∃ w, mix y z.2 w ∧ z.1 w then m 0 else !(m 0)

structure LexRule : Prop where
  empty : ∀ x, (∀ y, ¬ domain F x y) →
    firstQuery (domain F x) = none ∧ lexSend F x 0 = false ∧
    ∀ y m, lexDecode mix m (domain F x,y) = false
  first : ∀ x, (∃ y, domain F x y) →
    ∃ y, firstQuery (domain F x) = some y ∧
      (∀ z, domain F x z → y.val ≤ z.val) ∧ F x y (lexSend F x 0)
  correct : ∀ x z b, disclosed F x z b → lexDecode mix (lexSend F x) z = b

variable {F mix}

theorem lex_rule (h : Hybrid F mix) : LexRule F mix := by
  have first (x) (g : ∃ y, domain F x y) :
      ∃ y, firstQuery (domain F x) = some y ∧
        (∀ z, domain F x z → y.val ≤ z.val) ∧ F x y (lexSend F x 0) := by
    cases e : firstQuery (domain F x) with
    | none =>
      obtain ⟨y,hy⟩ := g
      exact False.elim ((firstQuery_none _).mp e y hy)
    | some y =>
      obtain ⟨⟨b,hb⟩,le⟩ := (firstQuery_some _ _).mp e
      refine ⟨y,rfl,le,?_⟩
      have he : F x y true ↔ b = true :=
        ⟨fun ht => (h x y y b true hb ht).mp ((h x y y b b hb hb).mpr rfl),
          fun gt => gt ▸ hb⟩
      simpa [lexSend,e,he] using hb
  refine ⟨?_,first,?_⟩
  · intro x g
    have e := (firstQuery_none _).mpr g
    exact ⟨e,by simp [lexSend,e],fun _ _ => by simp [lexDecode,e]⟩
  · rintro x ⟨D,z⟩ b ⟨e,hz⟩
    change D = domain F x at e
    subst D
    obtain ⟨y,hy,_,a⟩ := first x ⟨z,b,hz⟩
    simp only [lexDecode,hy,h x y z _ b a hz]
    cases lexSend F x 0 <;> cases b <;> simp

theorem one_lex (h : Hybrid F mix) : Deterministic (disclosed F) 1 :=
  ⟨lexSend F,lexDecode mix,h.lex_rule.correct⟩

end Hybrid

/-- Proposition 5(1), for any fixed order of the query alphabet. -/
theorem Expr.disclosed_first_ordered (a : Expr) (ha : a ≠ .B)
    [Finite a.compile.Y] [LinearOrder a.compile.Y] (n : ℕ) :
    ∃ mix, Hybrid (a.compile.task n) mix ∧ Hybrid.LexRule (a.compile.task n) mix := by
  suffices h : ∃ mix, Hybrid (a.compile.task n) mix from
    h.elim fun mix g => ⟨mix,g,g.lex_rule⟩
  cases a with
  | B => exact False.elim (ha rfl)
  | L a =>
    exact ⟨_,splice_correct (L := Blocks.build (fun i => (a.compile.F i).blockL))
      a.compile.L.sep⟩
  | R a =>
    exact ⟨_,splice_correct (L := Blocks.build (fun i => (a.compile.F i).blockR))
      a.compile.R.sep⟩

/-- One alphabet order is fixed for the expression before choosing any length. -/
theorem Expr.disclosed_first (a : Expr) (ha : a ≠ .B) :
    ∃ (_ : Finite a.compile.Y) (_ : LinearOrder a.compile.Y),
      ∀ n, ∃ mix, Hybrid (a.compile.task n) mix ∧ Hybrid.LexRule (a.compile.task n) mix := by
  letI := a.finite.2
  letI := Fintype.ofFinite a.compile.Y
  let e := Fintype.equivFin a.compile.Y
  letI := LinearOrder.lift' e e.injective
  exact ⟨inferInstance,inferInstance,a.disclosed_first_ordered ha⟩

end
end FirstBatch.II
