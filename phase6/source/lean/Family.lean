import Binary
import Disperser

/- Assemble the bounded fan-in layered graph. Every positive r has a witness.
   There are w+2 rows and w+1 columns. The extra column simplifies zero cases,
   and the last row collects all columns by a binary chain. -/
namespace Phase6B.Family
open Classical Phase6B.Stack Phase6B.Thrifty Phase6B.Guard Phase6B.Binary
     Phase6B.Disperser Phase6B.Semantic
noncomputable section

abbrev Node (w : Nat) := Fin (w+2) × Fin (w+1)
abbrev Matrix := Nat → Nat → Nat

def point (w i j : Nat) : Node w :=
  (⟨min i (w+1), by omega⟩, ⟨min j w, by omega⟩)

def rank {w : Nat} (x : Node w) : Nat :=
  if x.1.val ≤ w then x.1.val else w+1+x.2.val

def parents (w : Nat) (M : Matrix) (x : Node w) : List (Node w) :=
  let i := x.1.val
  let j := x.2.val
  if i=0 then []
  else if i=w+1 then
    if j=0 then [point w w 0]
    else [point w w j,point w (w+1) (j-1)]
  else point w (i-1) j ::
    (List.range (64*130)).map (fun k => point w (i-1) (M j k))

def root (w : Nat) := point w (w+1) w

variable {w r i j : Nat} {M : Matrix}

theorem point_of (x : Node w) : point w x.1.val x.2.val=x := by
  apply Prod.ext
  · apply Fin.ext
    exact Nat.min_eq_left (by omega)
  · apply Fin.ext
    exact Nat.min_eq_left (by omega)

theorem fst (hi : i ≤ w+1) : (point w i j).1.val=i := Nat.min_eq_left hi
theorem snd (hj : j ≤ w) : (point w i j).2.val=j := Nat.min_eq_left hj

theorem dist (i : Nat) : Distinct (point w i) w := by
  intro j hj k hk eq
  have := congrArg (fun x : Node w => x.2.val) eq
  simpa only [snd (i:=i) (Nat.le_of_lt hj),snd (i:=i) (Nat.le_of_lt hk)] using this

theorem not_root (hi : i ≤ w) : point w i j ≠ root w := by
  intro eq
  have same := congrArg (fun x : Node w => x.1.val) eq
  change (point w i j).1.val = (root w).1.val at same
  rw [root,fst (by omega),fst (by omega)] at same
  omega

theorem par_step (hi : i < w) (hj : j ≤ w) :
    parents w M (point w (i+1) j) =
    point w i j :: (List.range (64*130)).map (fun k => point w i (M j k)) := by
  simp only [parents,fst (by omega : i+1≤w+1),snd hj]
  rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]

theorem collect (hj : j ≤ w) :
    parents w M (point w (w+1) j) =
     if j=0 then [point w w 0] else [point w w j,point w (w+1) (j-1)] := by
  simp only [parents,fst (by omega : w+1≤w+1),snd hj]
  rw [if_neg (by omega),if_pos True.intro]

theorem bound (M : Matrix) (x : Node w) : (parents w M x).length ≤ 64*130+1 := by
  unfold parents
  dsimp
  split
  · simp
  split
  · split <;> simp
  · simp

theorem low (hi : i ≤ w) : rank (point w i j)=i := by
  rw [rank,fst (by omega),if_pos hi]

theorem high (hj : j ≤ w) : rank (point w (w+1) j)=w+1+j := by
  rw [rank,fst (by omega),if_neg (by omega),snd hj]

theorem ordered (M : Matrix) (x y : Node w) (h : y ∈ parents w M x) : rank y < rank x := by
  generalize hx : x.1.val = i
  generalize hy : x.2.val = j
  have hi : i ≤ w+1 := by omega
  have hj : j ≤ w := by omega
  have eq : point w i j=x := by rw [← hx,← hy,point_of]
  rw [← eq] at h ⊢
  by_cases last : i=w+1
  · rw [last] at h ⊢
    rw [collect hj] at h
    rw [high hj]
    by_cases zero : j=0
    · rw [if_pos zero,List.mem_singleton] at h
      rw [h,low (by omega)]
      omega
    rw [if_neg zero,List.mem_cons,List.mem_singleton] at h
    rcases h with a|a
    · rw [a,low (by omega)]
      omega
    · rw [a,high (by omega)]
      omega
  cases i with
  | zero =>
    simp only [parents,fst (by omega : 0≤w+1),if_pos rfl] at h
    exact False.elim (List.not_mem_nil h)
  | succ i =>
    rw [par_step (by omega) hj,List.mem_cons] at h
    rw [low (by omega)]
    rcases h with e | m
    · rw [e,low (by omega)]
      omega
    obtain ⟨k,_,e⟩ := List.mem_map.mp m
    rw [← e,low (by omega)]
    omega

#print axioms ordered

theorem ancestors (w : Nat) (M : Matrix) :
    Ancestors (predecessors (parents w M)) (root w) := by
  intro d full closed
  have lastRows : ∀ k ≤ w, d (point w (w+1) (w-k)) := by
    intro k
    induction k with
    | zero => exact fun _ => full
    | succ k ih =>
      intro hk
      apply closed _ _ (ih (by omega))
      rw [predecessors,collect (by omega),if_neg (by omega)]
      rw [show w-(k+1)=w-k-1 by omega]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  have allLast : ∀ j ≤ w, d (point w (w+1) j) := by
    intro j hj
    have h := lastRows (w-j) (by omega)
    rwa [show w-(w-j)=j by omega] at h
  have inner : ∀ j ≤ w, d (point w w j) := by
    intro j hj
    apply closed _ _ (allLast j hj)
    rw [predecessors,collect hj]
    by_cases h : j=0
    · rw [if_pos h,h]
      exact List.mem_cons_self
    rw [if_neg h]
    exact List.mem_cons_self
  have down : ∀ k ≤ w, ∀ j ≤ w, d (point w (w-k) j) := by
    intro k
    induction k with
    | zero => exact fun _ => inner
    | succ k ih =>
      intro hk j hj
      apply closed _ _ (ih (by omega) j hj)
      rw [predecessors,show w-k=w-(k+1)+1 by omega,par_step (by omega) hj]
      exact List.mem_cons_self
  intro x
  rw [← point_of x]
  by_cases h : x.1.val=w+1
  · rw [h]
    exact allLast _ (by omega)
  have got := down (w-x.1.val) (by omega) x.2.val (by omega)
  rwa [show w-(w-x.1.val)=x.1.val by omega] at got

theorem expansion (links : Connect r M) :
    Expands (arcs (predecessors (parents (64*r) M))) (tag (point (64*r))) (64*r) r (64*r) := by
  intro i hi B hB
  let touch := ParentOf (arcs (predecessors (parents (64*r) M))) (tag (point (64*r))) (64*r) i B
  have c := complement touch (64*r)
  apply Classical.byContradiction
  intro fail
  have miss : r ≤ card (fun j => ¬touch j) (64*r) := by
    change ¬ 64*r ≤ card touch (64*r)+r at fail
    omega
  obtain ⟨j,hj,b,k,hk,no⟩ := links _ _ miss hB
  apply no
  refine ⟨j,hj,b,?_⟩
  change point (64*r) i (M j k) ∈ parents (64*r) M (point (64*r) (i+1) j)
  rw [par_step hi (by omega)]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)

def nodes (w : Nat) : List (Node w) :=
  (List.ofFn (fun x : Fin (w+2) => x)).flatMap fun i =>
    List.ofFn fun j : Fin (w+1) => (i,j)

theorem node_count (w : Nat) : (nodes w).length = (w+2)*(w+1) := by
  unfold nodes
  have e : (List.ofFn (fun x : Fin (w+2) => x)).length=w+2 := List.length_ofFn
  conv => rhs; lhs; rw [← e]
  apply block_len
  exact fun i _ => List.length_ofFn

theorem node_mem (x : Node w) : x ∈ nodes w :=
  List.mem_flatMap.mpr ⟨x.1,List.mem_ofFn.mpr ⟨x.1,rfl⟩,List.mem_ofFn.mpr ⟨x.2,rfl⟩⟩

#print axioms ancestors
#print axioms expansion

def cap (d : Nat) := 2^d*(d+3)+1

theorem cap_mono {i j : Nat} (le : i ≤ j) : cap i ≤ cap j := by
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) (by omega)

def gates (w : Nat) (M : Matrix) := (nodes w).flatMap (block (parents w M))

theorem gate_count (w : Nat) (M : Matrix) :
    (gates w M).length ≤ (w+2)*(w+1)*cap (64*130+1) := by
  rw [← node_count,gates]
  generalize nodes w = L
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,block_size,
      Nat.add_comm (xs.length*_)]
    exact Nat.add_le_add (cap_mono (bound M x)) ih

theorem all_gates {g : Gate (Node w)} (h : Valid (parents w M) g) : g ∈ gates w M :=
  List.mem_flatMap.mpr ⟨owner g,node_mem _,in_block _ h⟩

theorem finite_binary (hr : 0 < r) :
    ∃ (P : Node (64*r) → List (Node (64*r))) (z : Node (64*r))
      (codes : List (Gate (Node (64*r)))),
    (∀ x, (P x).length ≤ 64*130+1) ∧
    (∀ x, ∀ y ∈ P x, rank y < rank x) ∧ Ancestors (predecessors P) z ∧
    codes.length ≤ (64*r+2)*(64*r+1)*cap (64*130+1) ∧
    (∀ x, Valid P x → x ∈ codes) ∧
    (∀ x, (kids P x).length ≤ 2) ∧
    (∀ f x, Valid P x → read P f (val P f) x = val P f x) ∧
    (∀ f, val P f (output P z)=f z) ∧
    ∀ (Q : Type) (B : Machine Q (Node (64*r))), solves P B z → honest P B z →
      ∀ states : List Q, (∀ q, q ∈ states) → 2^(17*r) < states.length := by
  obtain ⟨M,_,conn⟩ := disperser hr
  let w := 64*r
  refine ⟨parents w M,root w,gates w M,bound M,ordered M,ancestors w M,
    gate_count w M,fun _ h => all_gates h,indegree _,evaluates _,fun f => out _ f _,?_⟩
  intro Q B ok th states all
  let vs := distinct (select (nodes w) (fun x => x ≠ root w))
  have nv := distinct_nd (select (nodes w) (fun x => x ≠ root w))
  have covered : ∀ v, v≠root w → v ∈ vs := by
    intro v ne
    exact distinct_mem.mpr (sel_mem.mpr ⟨node_mem v,ne⟩)
  have nr : root w ∉ vs := fun m => (sel_mem.mp (distinct_mem.mp m)).2 rfl
  exact Phase6B.Binary.exponential (parents w M) B ok th (ancestors w M) states all hr
    (fun i _ => dist i) (expansion conn) vs nv covered nr
    (fun i hi _ _ => not_root (Nat.le_of_lt hi))

#print axioms gate_count
#print axioms finite_binary

end
end Phase6B.Family
