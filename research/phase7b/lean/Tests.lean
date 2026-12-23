import Separation

/- Here the unit of time is one literal test, excluding silent steps.
   The reduction to reread support uses sensitivity of the hard language. -/
namespace Phase7B.Tests
open Classical Phase6B.Ports Phase6B.Windows Phase6B.Semantic Phase6B.Eight
open Phase6B.Segments Phase6B.Boolean
noncomputable section
variable {I Q : Type} {n : Nat}

def seen : List I → List I
  | [] => []
  | i::t => if i∈t then seen t else i :: seen t

theorem seen_mem (i : I) (t : List I) : i ∈ seen t ↔ i∈t := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    rw [seen]
    by_cases h : j∈t
    · rw [if_pos h,ih,List.mem_cons]
      exact ⟨Or.inr, fun z => z.elim (fun e => e.symm ▸ h) id⟩
    · rw [if_neg h,List.mem_cons,ih,List.mem_cons]

theorem total (t : List I) : (seen t).length+cost t ≤ t.length := by
  unfold cost
  induction t with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    rw [seen,repeated,List.length_cons]
    by_cases hi : i∈t
    · rw [if_pos hi]
      split <;> (try rw [List.length_cons]) <;> omega
    · rw [if_neg hi,if_neg (fun h => hi h.1),List.length_cons]
      omega

theorem read_all {G : Graph (Fin n) Q} {x : Tape n} {t} (big : den≤n)
    (ok : Reliable G (hard n)) (w : Reads G x G.start t G.finish) (i : Fin n) : i∈t := by
  obtain ⟨u,p,hp,e,_⟩ := shift_transfer big
  have a := faithful e hp big G ok
  have v : Reads G (wordOf e (asPorts u p x)) G.start t G.finish := by rwa [flatten]
  have b := covers sensitive a (translate v) (decode e i)
  obtain ⟨j,hj,y⟩ := List.mem_map.mp b
  exact (decode_inj e j i y) ▸ hj

theorem cost_total {G : Graph (Fin n) Q} {x : Tape n} {t} (big : den≤n)
    (ok : Reliable G (hard n)) (w : Reads G x G.start t G.finish) : n+cost t ≤ t.length := by
  have u := list_bound (coord_nd n) (show List.finRange n ⊆ seen t from
    fun i _ => (seen_mem ..).mpr (read_all big ok w i))
  rw [List.length_finRange] at u
  exact Nat.le_trans (Nat.add_le_add_right u _) (total t)

def Fast (G : Graph (Fin n) Q) (x : Tape n) :=
  ∃ t, Reads G x G.start t G.finish ∧ t.length≤n+quota n

theorem fast_to_cheap (big : den≤n) (G : Graph (Fin n) Q) (ok : Reliable G (hard n))
    (x : Tape n) (p : Fast G x) : Cheap G (quota n) x := by
  obtain ⟨t,w,b⟩ := p
  exact ⟨t,w,Nat.le_of_add_le_add_left (Nat.le_trans (cost_total big ok w) b)⟩

theorem time_lower (big : den≤n) (G : Graph (Fin n) Q) (ok : Reliable G (hard n))
    (qs : List Q) (pool : ∀ q, q∈qs) (each : ∀ x, hard n x → Fast G x) :
    2^(n/step) < qs.length+quota n :=
  binary_lower big G ok qs pool (fun x h => fast_to_cheap big G ok x (each x h))

#print axioms cost_total
#print axioms time_lower
end
end Phase7B.Tests
