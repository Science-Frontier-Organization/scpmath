import FirstBatch.II.Flow
import Mathlib.Data.Finset.Max

/-! # Lemma 2, path queries for arbitrary networks. -/

namespace FirstBatch.II

/-- A finite directed network with distinct terminals and an s–t path.
No simplicity of the edge-endpoint map is required. -/
structure Network where
  V : Type
  E : Type
  finiteV : Finite V
  finiteE : Fintype E
  graph : Arcs V E
  s : V
  t : V
  distinct : s ≠ t
  connected : Nonempty (graph.Path s t)

namespace Network
open Finset
attribute [instance] finiteE finiteV
variable (G : Network)

abbrev Routes := G.graph.Path G.s G.t
abbrev IsCut := G.graph.Cuts G.s G.t

noncomputable def chosenCut := Classical.choose (G.graph.cut_pack G.distinct G.connected)
noncomputable def cutValue := G.chosenCut.card

theorem cut_spec :
    G.IsCut G.chosenCut ∧ 0 < G.cutValue ∧
    ∃ p : Fin G.cutValue → G.Routes, ∀ i j e, e ∈ (p i).val → e ∈ (p j).val → i = j :=
  Classical.choose_spec (G.graph.cut_pack G.distinct G.connected)

noncomputable def enumerate (C : Finset G.E) : Fin C.card ≃ C :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm

theorem meets {C : Finset G.E} (h : G.IsCut C) (p : G.Routes) :
    ∃ i, (G.enumerate C i).val ∈ p.val := by
  obtain ⟨e,he,hm⟩ := h p
  exact ⟨(G.enumerate C).symm ⟨e,he⟩,by simpa using hm⟩

/-- This attaches the two certificates to the original incidence relation. -/
noncomputable def certified : Net where
  Edge := G.E
  Path := G.Routes
  Uses := fun p e => e ∈ p.val
  cap := G.cutValue
  pos := G.cut_spec.2.1
  cut := fun i => (G.enumerate G.chosenCut i).val
  pick := fun p => Classical.choose (G.meets G.cut_spec.1 p)
  hit := fun p => Classical.choose_spec (G.meets G.cut_spec.1 p)
  pack := Classical.choose G.cut_spec.2.2
  apart := Classical.choose_spec G.cut_spec.2.2

theorem minimum {C : Finset G.E} (h : G.IsCut C) : G.cutValue ≤ C.card :=
  G.certified.minimal ⟨fun i => (G.enumerate C i).val,G.meets h⟩

theorem min_cut : IsLeast {m : ℕ | ∃ C, G.IsCut C ∧ C.card = m} G.cutValue := by
  refine ⟨⟨G.chosenCut,G.cut_spec.1,rfl⟩,?_⟩
  rintro _ ⟨C,h,rfl⟩
  exact G.minimum h

variable {I : Type}

def queries (H : I → Network) :
    Task ((i : I) × ((H i).E → Bool)) ((i : I) × (H i).Routes) :=
  fun x y b => ∃ (i : I) (c : (H i).E → Bool) (p : (H i).Routes),
    x = ⟨i,c⟩ ∧ y = ⟨i,p⟩ ∧ ∀ e ∈ p.val, c e = b

/-- Lemma 2. The theorem quantifies over every nonempty finite family, including the recursively generated series-parallel shapes. -/
theorem path_queries [Finite I] [Nonempty I] (H : I → Network) :
    ∃ K, IsGreatest (Set.range (fun i => (H i).cutValue)) K ∧
      SameCost (queries H) (indexTask K) := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨i,_,h⟩ := univ.exists_max_image (fun j => (H j).cutValue) univ_nonempty
  refine ⟨(H i).cutValue,⟨⟨i,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact h j (mem_univ _)
  · exact Net.family_equivalence (fun j => (H j).certified)
      (fun j => h j (mem_univ _)) ⟨i,rfl⟩

end Network
end FirstBatch.II
