import TapeMachine
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-! # Definition 3.2, including the quantifiers in (1) and (2) -/

namespace FirstBatch.VI.Footprint
open Phase7B Phase7B.TapeMachine Phase6B.Shift
open Phase6B.Segments Phase6B.Eight

variable {m n w : ℕ}

open Finset

/-- Query positions at which address i occurs, numbered from zero. -/
def visits (t : List (Fin n)) (i : Fin n) : Finset (Fin t.length) :=
  univ.filter (fun j => t.get j = i)

def rereads (t : List (Fin n)) : Finset (Fin n) :=
  univ.filter (fun i => 2 ≤ (visits t i).card)

theorem visits_card (t : List (Fin n)) (i : Fin n) :
    (visits t i).card = hits i t := by
  let p := fun j : Fin t.length =>
    @decide (t.get j = i) (Classical.propDecidable _)
  let l := (List.finRange t.length).filter p
  have hlen : hits i t = l.length := by
    have e := congrArg (List.countP (fun v => @decide (v = i) (Classical.propDecidable _))) (List.finRange_map_get t).symm
    rw [List.countP_map,List.countP_eq_length_filter,List.countP_eq_length_filter] at e
    rw [hits,List.countP_eq_length_filter]
    exact e
  have he : visits t i = l.toFinset := by
    ext j
    simp [l,p,visits]
  rw [he,hlen]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange _).filter p)

theorem rereads_eq (t : List (Fin n)) : rereads t = (repeated t).toFinset := by
  ext i
  simp only [rereads,mem_filter,mem_univ,true_and,visits_card,List.mem_toFinset,twice]

/-- The trace cost counts distinct reread addresses, with no multiplicity. -/
theorem rereads_card (t : List (Fin n)) : (rereads t).card = Phase7B.cost t := by
  rw [rereads_eq,List.toFinset_card_of_nodup (repeated_nd t)]
  rfl

def accepting (A : Machine) (x : Tape n) (t : List (Fin n)) :=
  (A.system n).Run x (A.start n) t

/-- Both directions in (1) apply to unrestricted acceptance. Clause (2)
requires a single accepting trace within the budget, separately for each x. -/
def Recognizes (A : Machine) (K : ℕ → ℕ) (F : Language) : Prop :=
  ∀ n (x : Tape n),
    (F n x ↔ ∃ t, accepting A x t) ∧
    (F n x → ∃ t, accepting A x t ∧ (rereads t).card ≤ K n)

theorem recognizes_iff (A : Machine) (K : ℕ → ℕ) (F : Language) :
    Recognizes A K F ↔ A.family.language = F ∧ A.family.Limited K := by
  constructor
  · intro h
    have eq : A.family.language = F :=
      funext fun n => funext fun x => propext (h n x).1.symm
    refine ⟨eq,?_⟩
    intro n x hx
    obtain ⟨t,ht,hc⟩ := (h n x).2 ((h n x).1.mpr hx)
    exact ⟨t,ht,(rereads_card t).symm.trans_le hc⟩
  · rintro ⟨rfl,h⟩ n x
    refine ⟨Iff.rfl,fun hx => ?_⟩
    obtain ⟨t,ht,hc⟩ := h n x hx
    exact ⟨t,ht,(rereads_card t).trans_le hc⟩

theorem definition32 (K : ℕ → ℕ) (F : Language) :
    TapeMachine.Class K F ↔ ∃ A : Machine, Recognizes A K F :=
  exists_congr (fun A => (recognizes_iff A K F).symm)

end FirstBatch.VI.Footprint
