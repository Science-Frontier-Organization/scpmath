import Ports

/- Query-only traces. No address or answer in this list is extra storage for a run. -/
namespace Phase7B
open Classical Phase6B.Eight Phase6B.Segments Phase6B.Frequency
noncomputable section

variable {I J Q : Type}

/-- Distinct coordinates queried at least twice, in an order fixed by the list. -/
def repeated : List I → List I
  | [] => []
  | i::t => if i ∈ t ∧ i ∉ repeated t then i :: repeated t else repeated t

def cost (t : List I) := (repeated t).length
def hits (i : I) (t : List I) := t.countP fun j => decide (j=i)

theorem repeated_nd (t : List I) : (repeated t).Nodup := by
  induction t with
  | nil => exact List.nodup_nil
  | cons i t ih =>
    rw [repeated]
    split
    · next h => exact List.nodup_cons.mpr ⟨h.2,ih⟩
    · exact ih

theorem mem_rep (j i : I) (t : List I) :
    j ∈ repeated (i::t) ↔ j ∈ repeated t ∨ (j=i ∧ i∈t) := by
  rw [repeated]
  by_cases h : i ∈ t ∧ i ∉ repeated t
  · rw [if_pos h,List.mem_cons,or_comm]
    simp [h.1]
  · rw [if_neg h]
    constructor
    · exact Or.inl
    · rintro (a|⟨rfl,b⟩)
      · exact a
      · exact Classical.byContradiction fun no => h ⟨b,no⟩

theorem positive_hits (i : I) (t : List I) : 0 < hits i t ↔ i ∈ t := by
  simp [hits,List.countP_pos_iff]

theorem twice (i : I) (t : List I) : i∈repeated t ↔ 2 ≤ hits i t := by
  induction t with
  | nil => simp [repeated,hits]
  | cons j t ih =>
    rw [mem_rep,ih]
    have h : hits i (j::t) = hits i t + if j=i then 1 else 0 := by
      simp [hits,List.countP_cons]
    rw [h]
    by_cases e : j=i
    · subst j
      simp [← positive_hits]
      omega
    · simp [e,Ne.symm e]

theorem zero_cost (t : List I) : cost t = 0 ↔ t.Nodup := by
  have aux : cost t=0 ↔ ∀ j, j ∉ repeated t := by
    unfold cost
    cases repeated t with
    | nil => simp
    | cons i u => simp; exact ⟨i,fun e => False.elim (e rfl)⟩
  rw [aux]
  clear aux
  induction t with
  | nil => simp [repeated]
  | cons i t ih =>
    rw [List.nodup_cons]
    constructor
    · intro h
      exact ⟨fun a => h i ((mem_rep ..).mpr (.inr ⟨rfl,a⟩)),
        ih.mp (fun j a => h j ((mem_rep ..).mpr (.inl a)))⟩
    · rintro ⟨h,e⟩ j a
      rcases (mem_rep ..).mp a with b | ⟨_,b⟩
      · exact ih.mpr e j b
      · exact h b

theorem rep_map (f : I → J) (inj : ∀ i j, f i=f j → i=j) (t : List I) :
    repeated (t.map f) = (repeated t).map f := by
  have mm (i : I) (r : List I) : f i ∈ r.map f ↔ i∈r := by
    constructor
    · intro h
      obtain ⟨j,hj,e⟩ := List.mem_map.mp h
      rwa [← inj _ _ e]
    · intro h
      exact List.mem_map.mpr ⟨i,h,rfl⟩
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [List.map_cons,repeated,ih,repeated]
    simp only [mm]
    split <;> rfl

theorem cost_map (f : I → J) (inj : ∀ i j, f i=f j → i=j) (t : List I) :
    cost (t.map f) = cost t := by
  simp only [cost,rep_map f inj,List.length_map]

def outside (r t : List I) := t.filter fun i => decide (i∉r)

theorem clean (r t : List I) (h : repeated t ⊆ r) : (outside r t).Nodup := by
  induction t with
  | nil => simp [outside]
  | cons i t ih =>
    have nd := ih (fun j e => h ((mem_rep ..).mpr (.inl e)))
    by_cases e : i∈r
    · simpa [outside,e] using nd
    · have no : i∉t := fun hi => e (h ((mem_rep ..).mpr (.inr ⟨rfl,hi⟩)))
      simp [outside,e,no] at nd ⊢
      exact nd

theorem reads_of_walk {G : Graph I Q} {x : Word I} {q s q'}
    (w : Walk G x q s q') : ∃ t, Reads G x q t q' := by
  induction w with
  | stop => exact ⟨_,.stop _⟩
  | free h _ ih => exact ⟨_,.free h ih.choose_spec⟩
  | test h _ ih => exact ⟨_,.test h ih.choose_spec⟩

def Cheap (G : Graph I Q) (k : Nat) (x : Word I) :=
  ∃ t, Reads G x G.start t G.finish ∧ cost t ≤ k

theorem noRepeat_eq (G : Graph I Q) (x : Word I) : Cheap G 0 x ↔ NoRepeat G x := by
  simp [Cheap,NoRepeat,zero_cost]

theorem reliable_iff (G : Graph I Q) (F : Word I → Prop) :
    Reliable G F ↔ ∀ x t, Reads G x G.start t G.finish → F x := by
  constructor
  · exact fun h x _ w => h x _ (to_walk w)
  · exact fun h x _ w => h x _ (reads_of_walk w).choose_spec

#print axioms twice
#print axioms noRepeat_eq
#print axioms reliable_iff
end
end Phase7B
