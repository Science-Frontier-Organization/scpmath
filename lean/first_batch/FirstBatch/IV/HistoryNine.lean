import FirstBatch.IV.HistoryColor
import Mathlib.Data.Fin.VecNotation

namespace FirstBatch.IV.Checks
open Finset

/-! The two copies of (0,2) have different labels. Each common endpoint
contributes separately, as in the four choices of endpoint types in B.1. -/

def edge : Fin 9 → Fin 5 × Fin 5 :=
  ![(0,2),(0,2),(1,2),(2,4),(0,1),(1,3),(3,4),(2,3),(1,4)]

def degree (t : Fin 5) :=
  (univ.filter fun i => (edge i).1 = t ∨ (edge i).2 = t).card

def shared (i j : Fin 9) : ℕ :=
  (if (edge i).1 = (edge j).1 then 1 else 0) +
  (if (edge i).1 = (edge j).2 then 1 else 0) +
  (if (edge i).2 = (edge j).1 then 1 else 0) +
  (if (edge i).2 = (edge j).2 then 1 else 0)

def J := ∑ i, (degree i).choose 2

def Nrb (R : Finset (Fin 9)) := ∑ i ∈ R, ∑ j ∈ univ \ R, shared i j

theorem endpoint_count :
    (∀ i, (edge i).1 < (edge i).2) ∧
    (univ : Finset (Fin 9)).powerset.card = 512 ∧ J = 25 ∧
    (∑ R ∈ (univ : Finset (Fin 9)).powerset, Nrb R) = 6400 ∧
    2 * (∑ R ∈ (univ : Finset (Fin 9)).powerset, Nrb R) = 2^9 * J := by
  have j : J = 25 := by decide +kernel
  have x : (∑ i : Fin 9, ∑ k ∈ univ.erase i, shared i k) = 50 := by decide +kernel
  have h := color_average univ shared
  rw [card_univ,Fintype.card_fin,x] at h
  refine ⟨by decide +kernel,by rw [card_powerset,card_univ,Fintype.card_fin]; decide,j,?_⟩
  rw [j]
  unfold Nrb
  omega

#print axioms endpoint_count
end FirstBatch.IV.Checks
