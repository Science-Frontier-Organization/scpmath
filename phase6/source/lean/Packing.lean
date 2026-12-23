import LocalPrice

/- One canonical cardinality per block mask. The live set can be truncated to
   that size, even though it is chosen after seeing the entire computation. -/
namespace Phase6B.Packing
open Classical Phase6B.Visits Phase6B.Semantic Phase6B.Guard Phase6B.LocalCount
noncomputable section
variable {A X : Type}

def pool (W : List (Block A)) := W.flatMap Block.cells

def hot (P : TraceOf A) (t : Nat) (W : List (Block A)) :=
  select W (fun U => 0 < excess P t U)

def live (P : TraceOf A) (t : Nat) (L : List (Block A)) :=
  select (pool L) (fun x => x ∈ P t)

def index (H C : Nat) (L : List (Block A)) :=
  max H ((pool L).length / (32*C))

def Legal (base : List A) (H C : Nat) (L : List (Block A)) :=
  (pool L).Nodup ∧ pool L ⊆ base ∧ index H C L ≤ (pool L).length

def masks (base : List A) (H C : Nat) (W : List (Block A)) :=
  select (patterns W) (Legal base H C)

theorem masks_length (base : List A) (H C : Nat) (W : List (Block A)) :
    (masks base H C W).length ≤ 2^W.length := by
  rw [← pattern_count W]
  exact List.Sublist.length_le List.filter_sublist

theorem chosen (p : X → Prop) (l : List X) : select l p ∈ patterns l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [sel_cons,patterns]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · exact List.mem_append.mpr (.inl ih)

theorem thin (p : Block A → Prop) (W : List (Block A)) :
    (pool (select W p)).Sublist (pool W) := by
  induction W with
  | nil => exact List.Sublist.refl []
  | cons u us ih =>
    rw [sel_cons]
    change (pool _).Sublist (u.cells ++ pool us)
    split
    · exact ih.append_left _
    · exact ih.trans (List.sublist_append_right _ _)

theorem selection (p : X → Prop) (l r : List X) :
    select (l++r) p = select l p ++ select r p := by simp [select]

theorem incidence {P : TraceOf A} (t : Nat) {C : Nat}
    (W : List (Block A)) (size : ∀ U ∈ W, U.cells.length ≤ U.w * C) :
    fee P W t ≤ (live P t (hot P t W)).length ∧
    (pool (hot P t W)).length ≤ (live P t (hot P t W)).length * (32*C) := by
  induction W with
  | nil => simp [fee,total,live,pool,hot,select]
  | cons U W ih =>
    obtain ⟨a,b⟩ := ih (fun y m => size y (List.mem_cons_of_mem _ m))
    have e : fee P (U::W) t = excess P t U + fee P W t := rfl
    rw [e]
    unfold hot at *
    rw [sel_cons]
    by_cases pay : 0 < excess P t U
    · rw [if_pos pay]
      have add (L : List (Block A)) : live P t (U::L)=occ P t U ++ live P t L :=
        selection _ _ _
      have area (L : List (Block A)) : pool (U::L) = U.cells ++ pool L := rfl
      rw [add,area,List.length_append,List.length_append,Nat.add_mul]
      have m := size U List.mem_cons_self
      have cost : U.w ≤ (occ P t U).length * 32 := by
        unfold excess at pay
        omega
      have more := Nat.mul_le_mul_right C cost
      rw [Nat.mul_assoc] at more
      have small : excess P t U ≤ (occ P t U).length := Nat.sub_le _ _
      omega
    · rw [if_neg pay]
      omega

#print axioms incidence
#print axioms masks_length

theorem space {H C : Nat} (ph : 0 < H) (pc : 0 < C) (L : List (Block A)) :
    (pool L).length ≤ 64*C*index H C L := by
  have pos : 0 < 32*C := by omega
  have div : (pool L).length / (32*C) < index H C L + 1 :=
    Nat.lt_succ_of_le (Nat.le_max_right _ _)
  have z := (Nat.div_lt_iff_lt_mul pos).mp div
  have l : H ≤ index H C L := Nat.le_max_left _ _
  have h := Nat.mul_le_mul_right (32*C)
    (show index H C L + 1 ≤ 2 * index H C L by omega)
  rw [show 2*index H C L*(32*C) = 64*C*index H C L by
    rw [show (64:Nat)=2*32 by decide]
    ac_rfl] at h
  exact Nat.le_trans (Nat.le_of_lt z) h

theorem extract {P : TraceOf A} {W : List (Block A)} {base : List A}
    {C H t : Nat} (pc : 0 < C) (sz : ∀ U ∈ W, U.cells.length ≤ U.w * C)
    (nd : (pool W).Nodup) (inc : pool W ⊆ base) (peak : H ≤ fee P W t) :
    ∃ L ∈ masks base H C W, ∃ J ∈ picks (index H C L) (pool L), J ⊆ P t := by
  let L := hot P t W
  have sub : (pool L).Sublist (pool W) := thin _ _
  have nl := sub.nodup nd
  have area := incidence (P:=P) t W sz
  have capacity : (pool L).length < ((live P t L).length+1) * (32*C) := by
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt area.2 (Nat.lt_add_of_pos_right (by omega))
  have enough : index H C L ≤ (live P t L).length :=
    Nat.max_le.mpr ⟨Nat.le_trans peak area.1, Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < 32*C)).mpr capacity)⟩
  have small : (live P t L).Sublist (pool L) := List.filter_sublist
  have legal : Legal base H C L :=
    ⟨nl,List.Subset.trans sub.subset inc,Nat.le_trans enough small.length_le⟩
  let F := (live P t L).take (index H C L)
  have part : F.Sublist (live P t L) := List.take_sublist _ _
  obtain ⟨J,pick,subJ⟩ := picks_find ((part.trans small).nodup nl) (part.trans small).subset
  have len : F.length = index H C L := by simp [F,List.length_take,Nat.min_eq_left enough]
  rw [len] at pick
  refine ⟨L,sel_mem.mpr ⟨chosen _ _,legal⟩,J,pick,?_⟩
  intro x m
  exact (sel_mem.mp (part.subset (subJ m))).2

#print axioms space
#print axioms extract

end
end Phase6B.Packing
