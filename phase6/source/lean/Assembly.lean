import Optimum

/- A concrete single-valued table for the optimal semantic lower bound.
Each port owns the consecutive names ending at its name. Unused inputs point
to name 0. Every mandatory dependency, including every left chain edge, is a
predecessor of a single uniquely produced nonzero name. -/
namespace Phase6B.Assembly
open Classical Phase6B.Semantic Phase6B.Visits Phase6B.LocalPrice
     Phase6B.Packing Phase6B.History Phase6B.Optimum
noncomputable section
set_option maxHeartbeats 1000000

abbrev half : Nat := 64*130
local notation "depth" => 16640
theorem slot_count : (depth:Nat) = 2*half := by decide
abbrev budgetC : Nat := 512*depth
abbrev Patch := Nat → Nat → Nat

def ports (d : Nat) := 256*2^d
def allot : Nat → Nat
  | 0 => 2*ports 0
  | d+1 => 2*ports (d+1) + 2*allot d

def outs (d a : Nat) := a+allot d-ports d

theorem room (d : Nat) : 2*ports d ≤ allot d := by
  cases d <;> rw [allot] <;> omega

theorem out_bounds (d a : Nat) :
    a+ports d ≤ outs d a ∧ outs d a + ports d = a+allot d := by
  have := room d
  unfold outs
  omega

theorem allocation (d : Nat) : allot d = 512*(d+1)*2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [allot,ih,ports,Nat.pow_succ,Nat.mul_add 512 (d+1) 1,Nat.add_mul,
        ← Nat.mul_assoc (512*(d+1)) (2^d) 2]
    omega

def samples (d : Nat) := (universal_links (h:=2^d) (by exact Nat.pow_pos (by decide))).choose

def Feeds (f : Patch) (d a w b u r : Nat) :=
  ∀ j < u, ∀ k < half, samples d j k < w → f (b+j) (r+k) = a+samples d j k

def Ready (f : Patch) : Nat → Nat → Prop
  | 0,a => ∀ j < 256, ∀ i < 256, f (outs 0 a+j) i = a+i
  | d+1,a =>
    let l := a + ports (d+1)
    let r := l + allot d
    let b := outs (d+1) a
    Ready f d l ∧ Ready f d r ∧
    Feeds f d a (ports (d+1)) l (ports d) 0 ∧
    Feeds f d a (ports (d+1)) r (ports d) 0 ∧
    Feeds f d a (ports (d+1)) b (ports (d+1)) 0 ∧
    Feeds f d (outs d l) (ports d) r (ports d) half ∧
    Feeds f d (outs d r) (ports d) b (ports (d+1)) half

def twoFeeds (d s t j k : Nat) : Nat :=
  if k < half then s+samples d j k else t+samples d j (k-half)

theorem ready_patch (d a : Nat) :
    ∃ f : Patch, ∀ g : Patch, (∀ q, a+ports d ≤ q → q < a+allot d → ∀ k, g q k=f q k) →
       Ready g d a := by
  induction d generalizing a with
  | zero =>
    refine ⟨fun _ i => a+i, ?_⟩
    intro g agree
    rw [Ready]
    intro j hj i _
    have p : ports 0 = 256 := rfl
    have b := out_bounds 0 a
    exact agree _ (by omega) (by omega) _
  | succ d ih =>
    let l := a + ports (d+1)
    let r := l + allot d
    let b := outs (d+1) a
    have small := room d
    have bend := out_bounds (d+1) a
    have bl : b = r+allot d := by
      unfold b r l outs
      rw [allot]
      omega
    have gb : b+ports (d+1) = a+allot (d+1) := bend.2
    obtain ⟨fl,hl⟩ := ih l
    obtain ⟨fr,hr⟩ := ih r
    let f : Patch := fun q k =>
      if b ≤ q then twoFeeds d a (outs d r) (q-b) k
      else if r+ports d ≤ q then fr q k
      else if r ≤ q then twoFeeds d a (outs d l) (q-r) k
      else if l+ports d ≤ q then fl q k
      else twoFeeds d a 0 (q-l) k
    refine ⟨f,?_⟩
    intro g agree
    have lo : l = a+ports (d+1) := rfl
    have ro : r = l+allot d := rfl
    have atL : ∀ j < ports d, ∀ k, g (l+j) k = twoFeeds d a 0 j k := by
      intro j hj k
      rw [agree _ (by omega) (by omega)]
      simp only [f,if_neg (show ¬ b ≤ l+j by omega),if_neg (show ¬ r+ports d ≤ l+j by omega),
                 if_neg (show ¬ r ≤ l+j by omega),if_neg (show ¬ l+ports d ≤ l+j by omega),
                 Nat.add_sub_cancel_left]
    have atR : ∀ j < ports d, ∀ k, g (r+j) k = twoFeeds d a (outs d l) j k := by
      intro j hj k
      rw [agree _ (by omega) (by omega)]
      simp only [f,if_neg (show ¬ b ≤ r+j by omega),if_neg (show ¬ r+ports d ≤ r+j by omega),
                 if_pos (show r ≤ r+j by omega),Nat.add_sub_cancel_left]
    have atB : ∀ j < ports (d+1), ∀ k, g (b+j) k = twoFeeds d a (outs d r) j k := by
      intro j hj k
      rw [agree _ (by omega) (by omega)]
      simp only [f,if_pos (show b ≤ b+j by omega),Nat.add_sub_cancel_left]
    rw [Ready]
    refine ⟨hl g ?_,hr g ?_,?_,?_,?_,?_,?_⟩
    · intro q u v k
      rw [agree _ (by omega) (by omega)]
      simp only [f,if_neg (show ¬ b ≤ q by omega),if_neg (show ¬ r+ports d ≤ q by omega),
                 if_neg (show ¬ r ≤ q by omega),if_pos u]
    · intro q u v k
      rw [agree _ (by omega) (by omega)]
      simp only [f,if_neg (show ¬ b ≤ q by omega),if_pos u]
    · intro j hj k hk _
      rw [Nat.zero_add,atL j hj,twoFeeds,if_pos hk]
    · intro j hj k hk _
      rw [Nat.zero_add,atR j hj,twoFeeds,if_pos hk]
    · intro j hj k hk _
      rw [Nat.zero_add,atB j hj,twoFeeds,if_pos hk]
    · intro j hj k _ _
      rw [atR j hj,twoFeeds,if_neg (show ¬half+k < half by omega),Nat.add_sub_cancel_left]
    · intro j hj k _ _
      rw [atB j hj,twoFeeds,if_neg (show ¬half+k < half by omega),Nat.add_sub_cancel_left]

theorem ready (d : Nat) : ∃ f, Ready f d 0 := by
  obtain ⟨f,h⟩ := ready_patch d 0
  exact ⟨f,h f (fun _ _ _ _ => rfl)⟩

#print axioms ready
#print axioms allocation

abbrev Name (N : Nat) := Fin (depth*N+2)
def nm (N i : Nat) : Name N := ⟨min i (depth*N+1),by omega⟩
variable {N a b i j k d : Nat}

theorem val (h : i ≤ depth*N+1) : (nm N i).val = i := by
  exact Nat.min_eq_left h

theorem lo (N) : (nm N 0).val = 0 := val (by omega)
theorem hi (N) : (nm N (depth*N+1)).val = depth*N+1 := val (by omega)
theorem flag (N) : nm N 0 ≠ nm N (depth*N+1) := by
  intro e
  have ne := congrArg Fin.val e
  rw [lo,hi] at ne
  omega

def backPtr (f : Patch) (i : Nat) :=
  min (depth*(f (i/depth) (i%depth)+1)) i

def table (f : Patch) (x y : Name N) : Name N :=
  if x.val ≤ depth*N ∧ y.val = backPtr f x.val then nm N (x.val+1) else nm N 0

theorem table_step (f : Patch) (h : i ≤ depth*N) :
    table f (nm N i) (nm N (backPtr f i)) = nm N (i+1) := by
  have l : backPtr f i ≤ i := Nat.min_le_right _ _
  rw [table,val (show i ≤ depth*N+1 by omega),
      val (show backPtr f i ≤ depth*N+1 by omega),if_pos ⟨h,rfl⟩]

theorem generated (N) (f : Patch) :
    Generates (table f) (nm N 0) (nm N (depth*N+1)) := by
  intro K cl
  suffices ∀ i, i ≤ depth*N+1 → K (nm N i) from this _ (by omega)
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro le
    cases i with
    | zero => exact cl.1
    | succ i =>
      have l : backPtr f i ≤ i := Nat.min_le_right _ _
      rw [← table_step f (show i ≤ depth*N by omega)]
      exact cl.2 _ _ (ih i (by omega) (by omega)) (ih _ (by omega) (by omega))

theorem required (f : Patch) (h : i ≤ depth*N) :
    Required (table f) (nm N i) (nm N (i+1)) ∧
    Required (table f) (nm N (backPtr f i)) (nm N (i+1)) := by
  have unique : ∀ x y : Name N, table f x y = nm N (i+1) →
      nm N i = x ∧ nm N (backPtr f i) = y := by
    intro x y e
    unfold table at e
    split at e
    · rename_i eq
      have z := congrArg Fin.val e
      rw [val (by omega),val (by omega)] at z
      have q : x.val = i := by omega
      rw [q] at eq
      have l : backPtr f i ≤ i := Nat.min_le_right _ _
      exact ⟨Fin.ext ((val (by omega)).trans q.symm),
            Fin.ext ((val (by omega)).trans eq.2.symm)⟩
    · have z := congrArg Fin.val e
      rw [lo,val (by omega)] at z
      omega
  exact ⟨fun a b e => .inl (unique a b e).1,fun a b e => .inr (unique a b e).2⟩

theorem beneath (f : Patch) (i : Nat) (h : i ≤ depth*N+1) :
    Below (table f) (nm N 0) (nm N (depth*N+1)) (nm N i) := by
  suffices ∀ q i, i+q=depth*N+1 →
      Below (table f) (nm N 0) (nm N (depth*N+1)) (nm N i) from
    this (depth*N+1-i) i (by omega)
  intro q
  induction q with
  | zero =>
    intro j e
    rw [Nat.add_zero] at e
    rw [e]
    exact .root
  | succ q ih =>
    intro j e
    apply Below.step (ih (j+1) (by omega)) _ (required f (by omega)).1
    intro eq
    have c := congrArg Fin.val eq
    rw [val (by omega),lo] at c
    omega

def chunk (N a w : Nat) : List (Name N) :=
  (List.range (depth*w)).map fun j => nm N (depth*a+j+1)

theorem chunk_size (N a w : Nat) : (chunk N a w).length = depth*w := by
  simp [chunk]

theorem chunk_mem {w} (x : Name N) (b : a+w ≤ N) :
    x ∈ chunk N a w ↔ depth*a < x.val ∧ x.val ≤ depth*(a+w) := by
  rw [chunk,List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have := List.mem_range.mp hj
    rw [val (by omega)]
    omega
  · rintro ⟨u,v⟩
    refine ⟨x.val-depth*a-1,List.mem_range.mpr (by omega),Fin.ext ?_⟩
    rw [val (by omega)]
    omega

theorem chunk_nd {w} (h : a+w ≤ N) : (chunk N a w).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j u v ne e
  have hi := List.mem_range.mp u
  have hj := List.mem_range.mp v
  have z := congrArg Fin.val e
  rw [val (by omega),val (by omega)] at z
  exact ne (by omega)

#print axioms generated
#print axioms required
#print axioms beneath
#print axioms chunk_nd

def target (N a j : Nat) : Name N := nm N (depth*(a+j+1))

def box (N d a : Nat) : Block (Name N) where
  w := 2^d
  cells := chunk N a (ports d) ++ chunk N (outs d a) (ports d)
  tag x := nm N (depth*((x.val-1)/depth+1))
  input := target N a
  output := target N (outs d a)

theorem dimensions (N d a) :
    (box N d a).cells.length = (box N d a).w * budgetC := by
  simp only [box,List.length_append,chunk_size,ports,budgetC]
  omega

theorem chunk_left : chunk N a (ports d) ⊆ (box N d a).cells :=
  fun _ h => List.mem_append.mpr (.inl h)

theorem chunk_right : chunk N (outs d a) (ports d) ⊆ (box N d a).cells :=
  fun _ h => List.mem_append.mpr (.inr h)

theorem tagged (h : i < N) (p : 0 < j) (q : j ≤ depth) :
    (box N d a).tag (nm N (depth*i+j)) = nm N (depth*(i+1)) := by
  change nm N (depth*(((nm N (depth*i+j)).val-1)/depth+1)) = _
  rw [val (by omega),show (depth*i+j-1)/depth=i by omega]

theorem owns {r : Nat} (le : r+ports d ≤ N)
    (inc : chunk N r (ports d) ⊆ (box N d a).cells) :
    Owns (box N d a) (target N r) := by
  constructor
  · intro i hi j hj eq
    change i < ports d at hi
    change j < ports d at hj
    have e := congrArg Fin.val eq
    unfold target at e
    rw [val (by omega),val (by omega)] at e
    omega
  · intro i hi
    change i < ports d at hi
    constructor
    · apply inc
      rw [chunk_mem _ le,target,val (by omega)]
      omega
    · rw [target,Nat.mul_add depth (r+i) 1]
      exact tagged (d:=d) (a:=a) (i:=r+i) (by omega) (by decide) (Nat.le_refl _)

theorem legal (h : a+allot d ≤ N) : Admissible (box N d a) := by
  have lo' := room d
  have hi' := out_bounds d a
  exact ⟨owns (r:=a) (by omega) chunk_left,owns (r:=outs d a) (by omega) chunk_right⟩

theorem cells_nd (h : a+allot d ≤ N) : (box N d a).cells.Nodup := by
  have z := out_bounds d a
  have u : a+ports d ≤ N := by omega
  have v : outs d a+ports d ≤ N := by omega
  apply List.pairwise_append.mpr
  refine ⟨chunk_nd u,chunk_nd v,?_⟩
  intro x l y r eq
  subst y
  have := (chunk_mem x u).mp l
  have := (chunk_mem x v).mp r
  omega

theorem within {x : Name N} (h : a+allot d ≤ N) (c : x ∈ (box N d a).cells) :
    (depth*a < x.val ∧ x.val ≤ depth*(a+ports d)) ∨
    (depth*(outs d a) < x.val ∧ x.val ≤ depth*(a+allot d)) := by
  have z := out_bounds d a
  rcases List.mem_append.mp c with l|r
  · exact .inl ((chunk_mem x (show a+ports d ≤ N by omega)).mp l)
  · have := (chunk_mem x (show outs d a+ports d ≤ N by omega)).mp r
    exact .inr (by omega)

theorem lane (f : Patch) {r} (h : r+ports d ≤ N)
    (inc : chunk N r (ports d) ⊆ (box N d a).cells)
    (j : Nat) (lj : j < ports d) (q : Nat) (hq : q < depth)
    (old : f (r+j) q < r+j) :
    Route (Required (table f)) (box N d a) (target N r j) (target N (f (r+j) q) 0) := by
  let p := r+j
  have pos : p < N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lj r) h
  have mem : ∀ k, 0 < k → k ≤ depth → nm N (depth*p+k) ∈ (box N d a).cells := by
    intro k u v
    apply inc
    rw [chunk_mem _ h,val (by omega)]
    dsimp [p]
    omega
  have tg : ∀ k, 0 < k → k ≤ depth →
      (box N d a).tag (nm N (depth*p+k)) = target N r j := by
    intro k u v
    exact tagged pos u v
  have travel : ∀ n k, 0 < k → k+n=depth →
      Route (Required (table f)) (box N d a) (target N r j) (nm N (depth*p+k)) := by
    intro n
    induction n with
    | zero =>
      intro k _ he
      have : depth*p+k = depth*(r+j+1) := by dsimp [p]; omega
      rw [this]
      exact .self
    | succ n ih =>
      intro k u v
      have st := ih (k+1) (by omega) (by omega)
      exact .prev st (mem (k+1) (by omega) (by omega)) (tg (k+1) (by omega) (by omega))
        (required f (i:=depth*p+k) (by omega)).1
  have st := travel (depth-(q+1)) (q+1) (by omega) (by omega)
  have z : backPtr f (depth*p+q) = depth*(f (r+j) q+0+1) := by
    have div : (depth*p+q)/depth=p := by omega
    have md : (depth*p+q)%depth=q := by omega
    rw [backPtr,div,md,Nat.add_zero,Nat.min_eq_left]
    dsimp [p]
    omega
  unfold target
  rw [← z]
  exact .prev st (mem (q+1) (by omega) (by omega)) (tg (q+1) (by omega) (by omega))
      (required f (i:=depth*p+q) (by omega)).2

#print axioms dimensions
#print axioms legal
#print axioms lane

theorem link_patch {f : Patch} {e s w r u}
    (le : s+w ≤ r) (hi' : r+ports e ≤ N)
    (cap : w ≤ 512*2^d) (wt : 2^e ≤ 2*2^d)
    (offset : u ≤ half)
    (inc : chunk N r (ports e) ⊆ (box N e a).cells)
    (feed : Feeds f d s w r (ports e) u) :
    Link (Required (table f)) (2^d) (target N s) w (box N e a) (target N r) := by
  have univ := (universal_links (h:=2^d) (Nat.pow_pos (by decide))).choose_spec.2
  apply univ _ _ _ _ _ _ cap wt
  intro j hj k hk lk
  change samples d j k < w at lk
  change j < ports e at hj
  have atK := feed j hj k hk lk
  have low : f (r+j) (u+k) < r+j := by omega
  have num : u+k < depth := by
    have cap' := slot_count
    change k < half at hk
    omega
  have go' := lane f hi' inc j hj (u+k) num low
  rw [atK] at go'
  have same : target N (s+samples d j k) 0 = target N s (samples d j k) := by
    simp [target]
  rw [same] at go'
  exact go'

def forest (N : Nat) : Nat → Nat → List (Block (Name N))
  | 0,a => [box N 0 a]
  | d+1,a =>
    let l := a + ports (d+1)
    box N (d+1) a :: (forest N d l ++ forest N d (l+allot d))

theorem network {f : Patch} (h : a+allot d ≤ N) (plan : Ready f d a) :
    Network (Required (table f)) (box N d a) (forest N d a) := by
  induction d generalizing a with
  | zero =>
    rw [forest]
    refine .leaf rfl (legal h) ?_
    intro j hj i hi
    have bounds := out_bounds 0 a
    have z : ports 0 = 256 := rfl
    have edge := plan j hj i hi
    have hi' : outs 0 a+ports 0 ≤ N := by omega
    have route := lane f hi' (chunk_right (d:=0) (a:=a)) j (by omega) i (by omega) (by omega)
    rw [edge,show target N (a+i) 0 = target N a i by simp [target]] at route
    exact route
  | succ d ih =>
    let l := a+ports (d+1)
    let r := l+allot d
    let b := outs (d+1) a
    have bounds := out_bounds (d+1) a
    have bl : b = r+allot d := by
      unfold b r l outs
      rw [allot]
      omega
    have l1 : l=a+ports (d+1) := rfl
    have r1 : r=l+allot d := rfl
    have b1 : b=outs (d+1) a := rfl
    have left := out_bounds d l
    have right := out_bounds d r
    have wp : ports (d+1) = 512*2^d := by rw [ports,Nat.pow_succ]; omega
    have wd : ports d ≤ 512*2^d := by unfold ports; omega
    have w' : 2^(d+1) = 2*2^d := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [Ready] at plan
    obtain ⟨hl,hr,f1,f2,f3,f4,f5⟩ := plan
    rw [forest]
    refine Network.fork (h:=2^d) (L:=box N d l) (R:=box N d r)
      (Nat.pow_pos (by decide)) w' rfl rfl (legal h)
        (ih (a:=l) (by omega) hl) (ih (a:=r) (by omega) hr) ?_ ?_ ?_ ?_ ?_
    · exact link_patch (r:=l) (s:=a) (e:=d) (w:=ports (d+1))
        (by omega) (by omega) (Nat.le_of_eq wp) (by omega) (Nat.zero_le _)
        (chunk_left (a:=l)) f1
    · exact link_patch (r:=r) (s:=a) (e:=d) (w:=ports (d+1))
        (by omega) (by omega) (Nat.le_of_eq wp) (by omega) (Nat.zero_le _)
        (chunk_left (a:=r)) f2
    · exact link_patch (r:=outs (d+1) a) (s:=a) (e:=d+1) (w:=ports (d+1))
        (by omega) (by omega) (Nat.le_of_eq wp) (Nat.le_of_eq w') (Nat.zero_le _) (chunk_right (a:=a)) f3
    · exact link_patch (r:=r) (s:=outs d l) (e:=d) (w:=ports d)
        (by omega) (by omega) wd (by omega) (Nat.le_refl _) (chunk_left (a:=r)) f4
    · exact link_patch (r:=outs (d+1) a) (s:=outs d r) (e:=d+1) (w:=ports d)
        (by omega) (by omega) wd (Nat.le_of_eq w') (Nat.le_refl _) (chunk_right (a:=a)) f5

#print axioms link_patch
#print axioms network

theorem covers (h : a+allot d ≤ N) :
    (pool (forest N d a)).Nodup ∧
    (∀ x ∈ pool (forest N d a), depth*a < x.val ∧ x.val ≤ depth*(a+allot d)) ∧
    (∀ X ∈ forest N d a, X.cells.length ≤ X.w*budgetC) := by
  induction d generalizing a with
  | zero =>
    have r := out_bounds 0 a
    rw [forest]
    simp only [pool,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_singleton]
    refine ⟨cells_nd h,?_,?_⟩
    · intro x hx
      have v := within h hx
      omega
    · rintro X rfl
      exact Nat.le_of_eq (dimensions ..)
  | succ d ih =>
    let l := a+ports (d+1)
    let r := l+allot d
    have bz := out_bounds (d+1) a
    have bl : outs (d+1) a = r+allot d := by
      unfold r l outs
      rw [allot]
      omega
    have l1 : l=a+ports (d+1) := rfl
    have r1 : r=l+allot d := rfl
    obtain ⟨ul,il,ml⟩ := ih (a:=l) (by omega)
    obtain ⟨ur,ir,mr⟩ := ih (a:=r) (by omega)
    have parts : pool (forest N (d+1) a) = (box N (d+1) a).cells ++
        (pool (forest N d l) ++ pool (forest N d r)) := by
      rw [forest]
      simp only [pool,List.flatMap_cons,List.flatMap_append]
      rfl
    rw [parts]
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨cells_nd h,List.pairwise_append.mpr ⟨ul,ur,?_⟩,?_⟩
      · intro x left y right eq
        subst y
        have v := il x left
        have u := ir x right
        omega
      · intro x cur y kid eq
        subst y
        have v := within h cur
        rcases List.mem_append.mp kid with left|right
        · have u := il x left
          omega
        · have u := ir x right
          omega
    · intro x hx
      rcases List.mem_append.mp hx with cur|kid
      · have v := within h cur
        omega
      · rcases List.mem_append.mp kid with left|right
        · have u := il x left
          omega
        · have u := ir x right
          omega
    · intro X hx
      rw [forest] at hx
      rcases List.mem_cons.mp hx with eq|kid
      · subst X
        exact Nat.le_of_eq (dimensions ..)
      · rcases List.mem_append.mp kid with left|right
        · exact ml X left
        · exact mr X right

def allNames (N) := chunk N 0 N

theorem names (x : Name N) : x ∈ allNames N ↔ 0 < x.val ∧ x.val ≤ depth*N := by
  simpa only [Nat.mul_zero,Nat.zero_add,allNames] using
    chunk_mem x (a:=0) (w:=N) (by omega)

theorem nonzero {x : Name N} (hs : x ≠ nm N 0) (hz : x ≠ nm N (depth*N+1)) :
    x ∈ allNames N := by
  have ub := x.isLt
  have e : x.val ≠ 0 := fun eq => hs (Fin.ext (eq.trans (lo N).symm))
  have g : x.val ≠ depth*N+1 := fun eq => hz (Fin.ext (eq.trans (hi N).symm))
  exact (names x).mpr (by omega)

theorem assembly (d : Nat) :
    ∃ f : Patch, Frame (table f) (nm (allot d) 0) (nm (allot d) (depth*allot d+1))
       (allNames (allot d)) budgetC (box (allot d) d 0) (forest (allot d) d 0) := by
  obtain ⟨f,plan⟩ := ready d
  have za : 0+allot d ≤ allot d := by omega
  obtain ⟨nd,inc,cap⟩ := covers za
  refine ⟨f,network za plan,?_,cap,nd,?_⟩
  · intro j hj
    change j < ports d at hj
    have z := out_bounds d 0
    exact beneath f (depth*(outs d 0+j+1)) (by omega)
  · intro x hx
    have z := inc x hx
    exact (names x).mpr (by omega)

#print axioms covers
#print axioms assembly

end
end Phase6B.Assembly
