import FirstBatch.II.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Lemma 2 for arbitrary finite directed multigraphs, part I

Edges have identities independent of their endpoints. We first work with
unrestricted walks and then extract vertex-simple paths. The flow invariant
is tested against every integer potential on the vertices. On an oriented
path the potential differences telescope.
-/

namespace FirstBatch.II
open Finset

structure Arcs (V E : Type) where
  tail : E → V
  head : E → V

namespace Arcs

variable {V E : Type} {u v w s t : V} {l : List E} {A : E → Prop}

inductive Walk (G : Arcs V E) (allow : E → Prop) : V → V → List E → Prop
  | nil (u : V) : Walk G allow u u []
  | cons {e : E} {v : V} {l : List E} (h : allow e) (p : Walk G allow (G.head e) v l) :
      Walk G allow (G.tail e) v (e::l)

def Simple (G : Arcs V E) (u : V) (l : List E) : Prop :=
  (u :: l.map G.head).Nodup

def Reach (G : Arcs V E) (A : E → Prop) (u v : V) := ∃ l, G.Walk A u v l

def Path (G : Arcs V E) (s t : V) :=
  {l : List E // G.Walk (fun _ => True) s t l ∧ G.Simple s l}

variable {G : Arcs V E}

theorem Walk.weaken (h : G.Walk A u v l) {B : E → Prop} (a : ∀ e, A e → B e) :
    G.Walk B u v l := by
  induction h with
  | nil _ => exact .nil _
  | cons he _ ih => exact .cons (a _ he) ih

theorem Walk.edge (h : G.Walk A u v l) (e : E) (he : e ∈ l) : A e := by
  induction h with
  | nil _ => cases he
  | cons ha _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ha
    · exact ih he

theorem Walk.snoc {e : E} (h : G.Walk A u v l) (he : v = G.tail e) (ha : A e) :
    G.Walk A u (G.head e) (l ++ [e]) := by
  induction h with
  | nil v => subst v; exact .cons ha (.nil _)
  | cons g _ ih => exact .cons g (ih he)

theorem Reach.step {e : E} (h : G.Reach A s (G.tail e)) (ha : A e) :
    G.Reach A s (G.head e) := by
  obtain ⟨l,g⟩ := h
  exact ⟨_,g.snoc rfl ha⟩

theorem Reach.refl (G : Arcs V E) (A : E → Prop) (u : V) : G.Reach A u u :=
  ⟨[],.nil u⟩

theorem Simple.tail {e : E} (h : G.Simple u (e::l)) : G.Simple (G.head e) l :=
  (List.nodup_cons.mp h).2

theorem Simple.edges (h : G.Simple u l) : l.Nodup :=
  List.Nodup.of_map G.head (List.nodup_cons.mp h).2

theorem Walk.suffix (h : G.Walk A u v l) (hs : G.Simple u l)
    (hw : w ∈ u :: l.map G.head) : ∃ m, G.Walk A w v m ∧ G.Simple w m := by
  induction h with
  | nil u =>
    simp at hw
    subst w
    exact ⟨[],.nil _,hs⟩
  | cons ha p ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_,.cons ha p,hs⟩
    · exact ih hs.tail hw

theorem Walk.shorten (h : G.Walk A u v l) :
    ∃ m, G.Walk A u v m ∧ G.Simple u m := by
  classical
  induction h with
  | nil u => exact ⟨[],.nil u,by simp [Simple]⟩
  | @cons e v l ha p ih =>
    obtain ⟨m,h₁,h₂⟩ := ih
    by_cases h : G.tail e ∈ G.head e :: m.map G.head
    · exact h₁.suffix h₂ h
    · exact ⟨_,.cons ha h₁,List.nodup_cons.mpr ⟨h,h₂⟩⟩

theorem Reach.path (h : G.Reach A s t) :
    ∃ p : G.Path s t, ∀ e, e ∈ p.val → A e := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm,hs⟩ := hl.shorten
  exact ⟨⟨m,hm.weaken (fun _ _ => trivial),hs⟩,hm.edge⟩

theorem Walk.cross (h : G.Walk A u v l) (P : V → Prop)
    (hu : P u) (hv : ¬ P v) : ∃ e ∈ l, P (G.tail e) ∧ ¬ P (G.head e) := by
  induction h with
  | nil _ => exact False.elim (hv hu)
  | @cons e v l _ _ ih =>
    by_cases a : P (G.head e)
    · obtain ⟨f,hf,b⟩ := ih a hv
      exact ⟨f,List.mem_cons_of_mem _ hf,b⟩
    · exact ⟨e,List.mem_cons_self,hu,a⟩

def dropV (G : Arcs V E) (φ : V → ℤ) (e : E) := φ (G.tail e) - φ (G.head e)

theorem Walk.telescope [DecidableEq E] (h : G.Walk A u v l) (hs : G.Simple u l)
    (φ : V → ℤ) : ∑ e ∈ l.toFinset, G.dropV φ e = φ u - φ v := by
  induction h with
  | nil _ => simp
  | @cons e v l _ _ ih =>
    have he := (List.nodup_cons.mp hs.edges).1
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using he),ih hs.tail,dropV]
    omega

variable [Fintype E]

def balance (G : Arcs V E) (f : E → Bool) (φ : V → ℤ) :=
  ∑ e, if f e then G.dropV φ e else 0

def Flow (G : Arcs V E) (s t : V) (f : E → Bool) (k : ℕ) :=
  ∀ φ, G.balance f φ = (k : ℤ) * (φ s - φ t)

def residual (G : Arcs V E) (f : E → Bool) : Arcs V E where
  tail := fun e => if f e then G.head e else G.tail e
  head := fun e => if f e then G.tail e else G.head e

def toggle [DecidableEq E] (f : E → Bool) (l : List E) (e : E) :=
  if e ∈ l then !(f e) else f e

theorem toggle_sum [DecidableEq E] (G : Arcs V E) (f : E → Bool) (l : List E) (φ : V → ℤ) :
    G.balance (toggle f l) φ = G.balance f φ +
      ∑ e ∈ l.toFinset, (G.residual f).dropV φ e := by
  have e : l.toFinset = univ.filter (fun e => e ∈ l) := by ext; simp
  rw [e,Finset.sum_filter,balance,balance,← Finset.sum_add_distrib]
  refine sum_congr rfl ?_
  intro e _
  by_cases he : e ∈ l <;> cases h : f e <;>
    simp [toggle,he,h,residual,dropV]

theorem Flow.augment [DecidableEq E] {f : E → Bool} {k : ℕ} (h : G.Flow s t f k)
    (p : (G.residual f).Path s t) : G.Flow s t (toggle f p.val) (k+1) := by
  intro φ
  rw [toggle_sum,h,p.property.1.telescope p.property.2,Int.natCast_add,Int.natCast_one,add_mul,one_mul]

theorem Flow.remove [DecidableEq E] {f : E → Bool} {k : ℕ} (h : G.Flow s t f (k+1))
    (p : G.Path s t) (g : ∀ e, e ∈ p.val → f e = true) :
    G.Flow s t (toggle f p.val) k := by
  intro φ
  have e : ∑ e ∈ p.val.toFinset, (G.residual f).dropV φ e =
      ∑ e ∈ p.val.toFinset, -G.dropV φ e := by
    apply sum_congr rfl
    intro e he
    simp [dropV,residual,g e (List.mem_toFinset.mp he)]
  rw [toggle_sum,h,e,Finset.sum_neg_distrib,p.property.1.telescope p.property.2,
    Int.natCast_add,Int.natCast_one,add_mul,one_mul]
  omega

end Arcs
end FirstBatch.II
