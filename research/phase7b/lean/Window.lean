import ProbeNormal

namespace Phase7B.Probe
open Uniform Phase6B.Semantic

def window (m : Nat) {n : Nat} (x : Tape n) : Tape m := fun i => bits x i.val
def changed (K : Nat → Nat) (f : Language) : Language := fun n x => f (K n) (window (K n) x)
def retape (n : Nat) {m : Nat} (t : List (Fin m)) := t.flatMap (fun i => ask n i.val)

variable {m n : Nat}

theorem window_eq (x : Tape n) : window n x=x := by
  funext i
  simp [window,bits,i.isLt]

theorem window_of_le (x : Tape n) (h : n≤m) : window n (window m x)=x := by
  funext i
  have u := Nat.lt_of_lt_of_le i.isLt h
  simp [window,bits,i.isLt,u]

theorem double_eq (U K : Nat → Nat) (f : Language) (x : Tape n)
    (h : K (U n)=n) (le : n≤U n) :
    changed U (changed K f) n x ↔ f n x := by
  unfold changed
  generalize e : K (U n) = k
  rw [e] at h
  subst k
  rw [window_of_le x le]

theorem retape_cat (a b : List (Fin m)) :
    retape n (a++b) = retape n a ++ retape n b := by simp [retape]
theorem retape_one (m n i : Nat) :
    retape n (ask m i)=ask n (if i<m then i else n) := by
  by_cases h : i<m <;> simp [ask,h,retape]

theorem retape_hits (j : Fin n) (t : List (Fin m)) :
    hits j (retape n t) = t.countP (fun i => decide (i.val=j.val)) := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [List.countP_cons]
    have a : retape n (i::t)=ask n i.val ++ retape n t := by simp [retape]
    by_cases h : i.val<n
    · rw [a,ask,dif_pos h,List.singleton_append]
      unfold hits at *
      rw [List.countP_cons,ih]
      simp only [Fin.ext_iff]
    · have ne : i.val≠j.val := by have := j.isLt; omega
      rw [a,ask,dif_neg h,List.nil_append,ih]
      simp [ne]

theorem retape_cost (n : Nat) (t : List (Fin m)) : cost (retape n t) ≤ cost t := by
  have h : (repeated (retape n t)).map Fin.val ⊆ (repeated t).map Fin.val := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [twice,retape_hits] at hj
    have e : j.val < m := by
      apply Classical.byContradiction
      intro hn
      have a : (fun i : Fin m => decide (i.val=j.val)) = (fun _ => false) := by
        funext i
        exact decide_eq_false (show i.val≠j.val by have := i.isLt; omega)
      simp [a] at hj
    refine List.mem_map.mpr ⟨⟨j.val,e⟩,?_,rfl⟩
    rw [twice,hits]
    simpa only [Fin.ext_iff] using hj
  have nd : ((repeated (retape n t)).map Fin.val).Nodup :=
    List.pairwise_map.mpr ((repeated_nd _).imp fun h e => h (Fin.ext e))
  simpa only [cost,List.length_map] using list_bound nd h

theorem total_cost (t : List (Fin m)) : cost t ≤ m := by
  have h := list_bound (repeated_nd t)
     (show repeated t ⊆ List.finRange m from fun i _ => fins_full i)
  simpa [cost] using h

#print axioms retape_cost
#print axioms total_cost
end Phase7B.Probe
