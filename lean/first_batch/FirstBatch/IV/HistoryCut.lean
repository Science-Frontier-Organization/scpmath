import FirstBatch.IV.Intervals
import Mathlib.Data.Fintype.Powerset

namespace FirstBatch.IV.Checks
open Finset

/-! Exact checks at five endpoints, including the dynamic program and
the comparison with enumeration of all packs. -/

variable {ι : Type*} {α : Type*} [DecidableEq ι] [LinearOrder α]
    (a : ι → Arc α) (S : Finset ι)

def table : List ι → α → ℕ
  | [], _ => 1
  | i :: xs, t => table xs t + if (a i).hi ≤ t then table xs (a i).lo else 0

theorem dp : ∃ xs : List ι, xs.Nodup ∧ xs.toFinset = S ∧
    xs.Pairwise (fun i j => (a j).hi ≤ (a i).hi) ∧
    ∀ t, table a xs t = countPacks (sep a) (leftOf a S t) := by
  classical
  refine Finset.strongInductionOn S ?_
  · intro S ih
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      exact ⟨[],by simp [table,leftOf]⟩
    obtain ⟨i,hi,big⟩ := S.exists_max_image (fun k => (a k).hi) h
    obtain ⟨xs,nd,eq,pw,tbl⟩ := ih _ (erase_ssubset hi)
    have ni : i ∉ xs := by rw [←List.mem_toFinset,eq]; simp
    refine ⟨i::xs,List.nodup_cons.mpr ⟨ni,nd⟩,by simp [eq,insert_erase hi],
      List.pairwise_cons.mpr ⟨?_,pw⟩,?_⟩
    · intro j hj
      rw [←List.mem_toFinset,eq] at hj
      exact big j (mem_of_mem_erase hj)
    intro t
    have e : leftOf a S t = if (a i).hi ≤ t then insert i (leftOf a (S.erase i) t)
        else leftOf a (S.erase i) t := by
      rw [leftOf,←insert_erase hi,filter_insert]
      simp [hi,leftOf]
    rw [table,tbl,tbl,e]
    split
    next ht =>
      have non : i ∉ leftOf a (S.erase i) t := by simp [leftOf]
      rw [countPacks_insert (sep_symm a) non]
      congr 2
      ext j
      simp only [mem_filter,leftOf,mem_erase,sep]
      have pi := (a i).proper
      have pj := (a j).proper
      symm
      constructor
      · rintro ⟨⟨⟨ne,mem⟩,_⟩,h⟩
        have := big j mem
        refine ⟨⟨ne,mem⟩,?_⟩
        rcases h with h|h
        · exact False.elim (not_le_of_gt (pj.trans_le this) h)
        · exact h
      · exact fun h => ⟨⟨h.1,h.2.trans (pi.le.trans ht)⟩,.inr h.2⟩
    next => exact Nat.add_zero _

def strictlyInside (i : ι) :=
  S.filter fun j => (a i).lo < (a j).lo ∧ (a j).hi < (a i).hi

theorem omission {i : ι} (hi : i ∈ S) :
    let delta := countPacks (sep a) S - countPacks (sep a) (S.erase i)
    0 < delta ∧ delta * countPacks (sep a) (strictlyInside a S i) ≤
      countPacks (sep a) (S.erase i) := by
  classical
  let out := (S.erase i).filter (sep a i)
  let ins := strictlyInside a S i
  have c : ∀ j ∈ out, ∀ k ∈ ins, sep a j k := by
    intro j hj k hk
    obtain ⟨_,u,v⟩ := mem_filter.mp hk
    rcases (mem_filter.mp hj).2 with e|e
    · exact .inr (v.le.trans e)
    · exact .inl (e.trans u.le)
  have hd : Disjoint out ins :=
    disjoint_left.mpr fun j hj hk => sep_irrefl a j (c j hj j hk)
  have s : ins ⊆ S.erase i := by
    intro j hj
    obtain ⟨h,u,_⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun e => (ne_of_lt u) (by rw [e]),h⟩
  have h : out ∪ ins ⊆ S.erase i := union_subset (filter_subset _ _) s
  rw [countPacks_erase (sep_symm a) hi,Nat.add_sub_cancel_left]
  exact ⟨countPacks_pos _ _,by
    rw [←countPacks_union (sep_symm a) hd c]
    exact countPacks_mono _ h⟩

abbrev Pair5 := {p : Fin 5 × Fin 5 // p.1 < p.2}
def five (p : Pair5) : Arc (Fin 5) := ⟨p.val.1,p.val.2,p.property⟩

theorem family_counts :
    let U := (univ : Finset Pair5)
    U.card = 10 ∧ U.powerset.card = 1024 ∧
      (∑ _ ∈ U.powerset, (univ : Finset (Fin 5)).card) = 5120 ∧
      (∑ S ∈ U.powerset, S.card) = 5120 := by
  intro U
  have ten : U.card = 10 := by unfold U; decide +kernel
  refine ⟨ten,by rw [card_powerset,ten]; decide,
    by rw [sum_const,card_powerset,ten,card_univ,Fintype.card_fin]; decide,?_⟩
  rw [sum_powerset_apply_card (fun n => n),ten]
  decide +kernel

theorem five_positions (S : Finset Pair5) :
    (∃ xs : List Pair5, xs.Nodup ∧ xs.toFinset = S ∧
      xs.Pairwise (fun i j => (five j).hi ≤ (five i).hi) ∧
      ∀ t, table five xs t = countPacks (sep five) (leftOf five S t)) ∧
    (∀ t, countPacks (sep five) S =
      countPacks (sep five) (leftOf five S t) * countPacks (sep five) (rightOf five S t) +
      ∑ i ∈ crosses five S t, countPacks (sep five) (leftOf five S (five i).lo) *
        countPacks (sep five) (rightOf five S (five i).hi)) ∧
    (∀ i ∈ S, let delta := countPacks (sep five) S - countPacks (sep five) (S.erase i)
              0 < delta ∧ delta * countPacks (sep five) (strictlyInside five S i) ≤
                countPacks (sep five) (S.erase i)) :=
  ⟨dp _ _,fun t => cut_count _ _ t,fun _ hi => omission _ _ hi⟩

#print axioms family_counts
#print axioms five_positions
end FirstBatch.IV.Checks
