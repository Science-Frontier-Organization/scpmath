import Std

/- Elementary part of Fr8. Integer positions, ports, strict (nonempty) paths.
   No automaton lower bound or asymptotic assumption is imported here. -/
namespace Phase6B.FiniteRuns
open Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem pigeon (m n : Nat) (f : Nat → Nat)
    (h : n < m) (bound : ∀ i, i < m → f i < n) :
    ∃ i j, i < j ∧ j < m ∧ f i = f j := by
  induction n generalizing m f with
  | zero => have := bound 0 h; omega
  | succ n ih =>
    by_cases rep : ∃ i, i < m-1 ∧ f i = f (m-1)
    · obtain ⟨i,hi,he⟩ := rep
      exact ⟨i,m-1,hi,by omega,he⟩
    let z := f (m-1)
    let g := fun i => if f i < z then f i else f i - 1
    have boundz : z < n+1 := bound (m-1) (by omega)
    have neq : ∀ i, i < m-1 → f i ≠ z := by
      exact fun i hi he => rep ⟨i,hi,he⟩
    have small : ∀ i, i < m-1 → g i < n := by
      intro i hi
      have := bound i (by omega)
      have hh := neq i hi
      dsimp [g]
      split <;> omega
    obtain ⟨i,j,ij,jm,e⟩ := ih (m-1) g (by omega) small
    refine ⟨i,j,ij,by omega,?_⟩
    have ni := neq i (by omega)
    have nj := neq j jm
    dsimp [g] at e
    split at e <;> split at e <;> omega

def Step (x : Nat → Int) (l r : Nat) :=
  ∀ i, l ≤ i → i < r → x i - 1 ≤ x (i+1) ∧ x (i+1) ≤ x i + 1

theorem first_up {x : Nat → Int} {l r : Nat}
    (step : Step x l r) (lr : l ≤ r) {v : Int} (lo : x l ≤ v) (hi : v ≤ x r) :
    ∃ i, l ≤ i ∧ i ≤ r ∧ x i = v ∧ ∀ j, l ≤ j → j < i → x j < v := by
  induction r using Nat.strongRecOn with
  | ind k rec =>
    by_cases pre : ∃ t, l ≤ t ∧ t < k ∧ v ≤ x t
    · obtain ⟨t,lt,tk,vt⟩ := pre
      obtain ⟨a,al,at',av,p⟩ := rec t tk (fun i li it' => step i li (by omega)) lt vt
      exact ⟨a,al,by omega,av,p⟩
    have before : ∀ t, l ≤ t → t < k → x t < v :=
      fun t lt tk => Int.lt_of_not_ge (fun bad => pre ⟨t,lt,tk,bad⟩)
    refine ⟨k,lr,by omega,?_,before⟩
    by_cases eq : l=k
    · subst k; omega
    have ff := before (k-1) (by omega) (by omega)
    have gg := step (k-1) (by omega) (by omega)
    rw [show k-1+1=k by omega] at gg
    omega

#print axioms pigeon
#print axioms first_up

theorem pos_piece {x : Nat → Int} {l r P : Nat} {q : Nat → Nat}
    (step : Step x l r) (lr : l ≤ r)
    (cap : ∀ i, l ≤ i → i ≤ r → q i < P) (high : x l + P < x r) :
    ∃ i j, l ≤ i ∧ i < j ∧ j ≤ r ∧ q i = q j ∧ x i < x j := by
  have first : ∀ k : Nat, ∃ i, k ≤ P →
      l ≤ i ∧ i ≤ r ∧ x i = x l + (k : Int) ∧
      ∀ j, l ≤ j → j < i → x j < x l + (k : Int) := by
    intro k
    by_cases ok : k ≤ P
    · obtain ⟨i,h⟩ := first_up step lr (v := x l + (k:Int)) (by omega) (by omega)
      exact ⟨i,fun _ => h⟩
    · exact ⟨0,fun h => False.elim (ok h)⟩
  let v := fun k => choose (first k)
  have hv : ∀ k, k ≤ P → l ≤ v k ∧ v k ≤ r ∧ x (v k) = x l + (k:Int) ∧
      ∀ j, l ≤ j → j < v k → x j < x l + (k:Int) :=
    fun k => choose_spec (first k)
  obtain ⟨i,j,ij,jp,he⟩ := pigeon (P+1) P (fun k => q (v k)) (by omega)
    (fun k hk => cap _ (hv k (by omega)).1 (hv k (by omega)).2.1)
  obtain ⟨li,_,ei,pr⟩ := hv i (by omega)
  obtain ⟨lj,jr,ej,_⟩ := hv j (by omega)
  have lt : v i < v j := by
    by_cases e : v i = v j
    · rw [e] at ei; omega
    by_cases h : v j < v i
    · have := pr (v j) lj h; omega
    omega
  exact ⟨v i,v j,li,lt,jr,he,by omega⟩

def BackOK (x : Nat → Int) (l r P : Nat) :=
  ∀ i j, l ≤ i → i ≤ j → j ≤ r → x i ≤ x j + P

def DividesAt (x : Nat → Int) (l r : Nat) (a b c : Int) (m : Nat) :=
  l ≤ m ∧ m ≤ r ∧ x m = c ∧ (∀ i, l ≤ i → i < m → x i ≠ b) ∧
    (∀ j, m ≤ j → j ≤ r → x j ≠ a)

theorem separate_up {x : Nat → Int} {l r P : Nat} {a b c : Int}
    (step : Step x l r) (ac : a + P < c) (cb : c + P < b)
    (hitA : ∃ i, l ≤ i ∧ i ≤ r ∧ x i = a)
    (hitB : ∃ i, l ≤ i ∧ i ≤ r ∧ x i = b) (rev : BackOK x l r P) :
    ∃ m, DividesAt x l r a b c m := by
  obtain ⟨i,li,ir,ei⟩ := hitA
  obtain ⟨j,lj,jr,ej⟩ := hitB
  have ij : i ≤ j := by
    by_cases he : i ≤ j
    · exact he
    have := rev j i lj (by omega) ir
    omega
  have sub : Step x i j := fun k ik kj => step k (by omega) (by omega)
  obtain ⟨m,im,mj,em,_⟩ := first_up sub ij (v := c) (by omega) (by omega)
  refine ⟨m,by omega,by omega,em,?_,?_⟩
  · intro k lk km
    have := rev k m lk (by omega) (by omega)
    omega
  · intro k mk kr
    have := rev m k (by omega) mk kr
    omega

theorem flip_step {x : Nat → Int} {l r : Nat} (step : Step x l r) :
    Step (fun i => -x i) l r := by
  intro i li ir
  have := step i li ir
  dsimp
  omega

theorem separate_down {x : Nat → Int} {l r P : Nat} {a b c : Int}
    (step : Step x l r) (ac : a + P < c) (cb : c + P < b)
    (hitA : ∃ i, l ≤ i ∧ i ≤ r ∧ x i = a)
    (hitB : ∃ i, l ≤ i ∧ i ≤ r ∧ x i = b)
    (rev : BackOK (fun i => -x i) l r P) :
    ∃ m, DividesAt x l r b a c m := by
  obtain ⟨i,li,ir,ei⟩ := hitA
  obtain ⟨j,lj,jr,ej⟩ := hitB
  obtain ⟨m,lm,mr,em,bef,aft⟩ := separate_up (flip_step step)
    (a := -b) (b := -a) (c := -c) (by omega) (by omega)
    ⟨j,lj,jr,congrArg Neg.neg ej⟩ ⟨i,li,ir,congrArg Neg.neg ei⟩ rev
  change -x m = -c at em
  refine ⟨m,lm,mr,by omega,?_,?_⟩
  · intro k lk km
    exact fun h => bef k lk km (congrArg Neg.neg h)
  · intro k mk kr
    exact fun h => aft k mk kr (congrArg Neg.neg h)

#print axioms pos_piece
#print axioms separate_up
#print axioms separate_down

abbrev Paths := Nat → Int → Nat → Prop
def Joins (R : Paths) := ∀ a b c i j, R a i b → R b j c → R a (i+j) c
def Along (R : Paths) (x : Nat → Int) (q : Nat → Nat) (l r : Nat) :=
  ∀ i j, l ≤ i → i < j → j ≤ r → R (q i) (x j - x i) (q j)

variable {R : Paths} {p : Nat} {d : Int}
theorem copies (al : Joins R) (h : R p d p) (n : Nat) (pos : 0<n) :
    R p ((n:Int)*d) p := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n; simpa using h
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    exact al _ _ _ _ _ (ih (by omega)) h

theorem cancel (al : Joins R) {a b : Int}
    (pos : 0<a) (neg : b<0) (u : R p a p) (v : R p b p) : R p 0 p := by
  have t := al _ _ _ _ _ (copies al u (-b).toNat (by omega))
    (copies al v a.toNat (by omega))
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.neg_mul,Int.mul_comm b a,show -(a*b)+a*b=0 by omega] at t
  exact t

variable {x : Nat → Int} {q : Nat → Nat} {l r i j P : Nat}
theorem stretch (al : Joins R) (walk : Along R x q l r) (li : l ≤ i)
    (ij : i < j) (jr : j ≤ r) (same : q i = q j) (n : Nat) :
    R (q l) ((x r - x l) + (n:Int)*(x j - x i)) (q r) := by
  have inner : R (q i) (x j-x i) (q i) := by
    have := walk i j li ij jr
    rw [←same] at this
    exact this
  have loops := copies al inner (n+1) (by omega)
  rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at loops
  have start : R (q l) ((x j-x l) + (n:Int)*(x j-x i)) (q j) := by
    rw [←same]
    by_cases e : l=i
    · subst l; rw [Int.add_comm]; exact loops
    have t := al _ _ _ _ _ (walk l i (by omega) (by omega) (by omega)) loops
    rwa [show x i - x l + ((n:Int)*(x j-x i)+(x j-x i)) =
           x j-x l + (n:Int)*(x j-x i) by omega] at t
  by_cases e : j=r
  · subst r; exact start
  have t := al _ _ _ _ _ start (walk j r (by omega) (by omega) (by omega))
  rwa [show x j-x l + (n:Int)*(x j-x i)+(x r-x j) =
        x r-x l + (n:Int)*(x j-x i) by omega] at t

theorem signed_to_zero (al : Joins R) (walk : Along R x q l r) (lr : l<r)
    (same : q l = q r)
    (plus : ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ q a = q b ∧ x a < x b)
    (minus : ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ q a = q b ∧ x b < x a) :
    R (q l) 0 (q l) := by
  have main := walk l r (by omega) lr (by omega)
  rw [←same] at main
  by_cases hp : 0 < x r - x l
  · obtain ⟨a,b,la,ab,br,eq,hx⟩ := minus
    let n := (x r - x l + 1).toNat
    have t := stretch al walk la ab br eq n
    rw [←same] at t
    have ltn : x r - x l < (n:Int) := by dsimp [n]; omega
    have hn := Int.mul_le_mul_of_nonneg_left (show x b - x a ≤ -1 by omega)
      (show 0 ≤ (n:Int) by omega)
    rw [Int.mul_neg,Int.mul_one] at hn
    exact cancel al hp (by omega) main t
  by_cases hn : x r - x l < 0
  · obtain ⟨a,b,la,ab,br,eq,hx⟩ := plus
    let n := (x l - x r + 1).toNat
    have t := stretch al walk la ab br eq n
    rw [←same] at t
    have ltn : x l - x r < (n:Int) := by dsimp [n]; omega
    have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x b - x a by omega)
      (show 0 ≤ (n:Int) by omega)
    rw [Int.mul_one] at hm
    exact cancel al (by omega) hn t main
  rwa [show x r - x l = 0 by omega] at main

#print axioms cancel
#print axioms stretch
#print axioms signed_to_zero

theorem not_back {u v : Nat} (step : Step x u v)
    (cap : ∀ k, u ≤ k → k ≤ v → q k < P)
    (h : ¬ BackOK x u v P) :
    ∃ i j, u ≤ i ∧ i < j ∧ j ≤ v ∧ q i = q j ∧ x j < x i := by
  apply byContradiction
  intro denied
  apply h
  intro a b ua ab bv
  apply Int.le_of_not_gt
  intro drop
  have small : Step x a b := fun k ak kb => step k (by omega) (by omega)
  obtain ⟨i,j,ai,ij,jb,eq,up⟩ := pos_piece (flip_step small) ab (q:=q) (P:=P)
    (fun k ak kb => cap _ (by omega) (by omega)) (by omega)
  change -x i < -x j at up
  exact denied ⟨i,j,by omega,ij,by omega,eq,by omega⟩

theorem turning {u v : Nat} {a b c : Int}
    (al : Joins R) (walk : Along R x q l r) (lr : l<r)
    (same : q l = q r) (lu : l ≤ u) (vr : v ≤ r)
    (step : Step x u v) (cap : ∀ k, u ≤ k → k ≤ v → q k < P)
    (ac : a + P < c) (cb : c + P < b)
    (hitA : ∃ i, u ≤ i ∧ i ≤ v ∧ x i = a)
    (hitB : ∃ i, u ≤ i ∧ i ≤ v ∧ x i = b) :
    (∃ m, DividesAt x u v a b c m) ∨
    (∃ m, DividesAt x u v b a c m) ∨ R (q l) 0 (q l) := by
  by_cases ok : BackOK x u v P
  · exact .inl (separate_up step ac cb hitA hitB ok)
  by_cases down : BackOK (fun k => -x k) u v P
  · exact .inr (.inl (separate_down step ac cb hitA hitB down))
  obtain ⟨i,j,ui,ij,jv,eq,neg⟩ := not_back step cap ok
  obtain ⟨i',j',ui',ij',jv',eq',pos⟩ := not_back (flip_step step) cap down
  change -x j' < -x i' at pos
  exact .inr (.inr (signed_to_zero al walk lr same
    ⟨i',j',by omega,ij',by omega,eq',by omega⟩
    ⟨i,j,by omega,ij,by omega,eq,neg⟩))

#print axioms turning

theorem pack_lt {u v n m : Nat} (a : u<n) (b : v<m) : u*m+v < n*m := by
  have := Nat.mul_le_mul_right m (show u.succ ≤ n from a)
  rw [Nat.succ_mul] at this
  omega

theorem unpack {u v u' v' m : Nat} (b : v<m) (b' : v'<m)
    (eq : u*m+v = u'*m+v') : u=u' ∧ v=v' := by
  by_cases e : u=u'
  · subst u'; exact ⟨rfl,by omega⟩
  by_cases lt : u<u'
  · have := pack_lt lt b; omega
  have := pack_lt (show u'<u by omega) b'
  omega

structure Model where
  a : Int
  b : Int
  c : Int
  entry : Nat → Int
  exit : Nat → Int
  edge : Nat → Nat → Int → Nat → Int → Nat → Prop
  localize : ∀ i j u v x p y q, edge i j x p y q →
    (i=u ∨ x≠a) → (j=v ∨ x≠b) → edge u v x p y q

inductive Route (M : Model) (i j : Nat) : Int → Nat → Int → Nat → Prop
| refl (x s) : Route M i j x s x s
| last {x s y t z w} : Route M i j x s y t → M.edge i j y t z w → Route M i j x s z w

variable {M : Model} {H : Nat}

theorem route_cat {a b c : Int} {d e f : Nat}
    (u : Route M i j a d b e) (v : Route M i j b e c f) : Route M i j a d c f := by
  induction v with
  | refl => exact u
  | last h step ih => exact .last ih step

theorem route_of_interval (lr : l ≤ r)
    (edges : ∀ k, l ≤ k → k < r → M.edge i j (x k) (q k) (x (k+1)) (q (k+1))) :
    Route M i j (x l) (q l) (x r) (q r) := by
  induction r with
  | zero =>
    have e : l=0 := by omega
    subst l; exact .refl _ _
  | succ r ih =>
    by_cases e : l=r+1
    · subst l; exact .refl _ _
    exact .last (ih (by omega) (fun k lk kr => edges k lk (by omega)))
      (edges r (by omega) (by omega))

def Extra (M : Model) (H p z : Nat) :=
  ∀ i j, i < H → j < H → i ≠ j → ¬ Route M i j (M.entry p) p (M.exit z) z

def LeftHalf (M : Model) (i j p y : Nat) := Route M i j (M.entry p) p M.c y
def RightHalf (M : Model) (i j y z : Nat) := Route M i j M.c y (M.exit z) z
def Shows (M : Model) (H i d p y z : Nat) :=
  Extra M H p z ∧
    ((d=0 ∧ ∀ j, LeftHalf M i j p y ∧ RightHalf M j i y z) ∨
     (d=1 ∧ ∀ j, LeftHalf M j i p y ∧ RightHalf M i j y z))

theorem splice {d p y z : Nat} (ih : i<H) (jh : j<H)
    (A : Shows M H i d p y z) (B : Shows M H j d p y z) : i=j := by
  apply byContradiction
  intro diff
  rcases A.2 with ⟨u,L⟩ | ⟨u,L⟩ <;> rcases B.2 with ⟨v,R'⟩ | ⟨v,R'⟩
  · exact A.1 i j ih jh diff (route_cat (L j).1 (R' i).2)
  · omega
  · omega
  · exact A.1 j i jh ih (Ne.symm diff) (route_cat (L j).1 (R' i).2)

def record (P d p y z : Nat) := ((d*P+p)*P+y)*P+z
def Seen (M : Model) (H P i k : Nat) :=
  ∃ d p y z, d<2 ∧ p<P ∧ y<P ∧ z<P ∧ Shows M H i d p y z ∧ k = record P d p y z

theorem record_bound (cover : ∀ i, i < H → ∃ k, Seen M H P i k) :
    H ≤ 2*P*P*P := by
  apply Nat.le_of_not_gt
  intro many
  have sel : ∀ i, ∃ k, i<H → Seen M H P i k := by
    intro i
    by_cases hi : i<H
    · obtain ⟨k,w⟩ := cover i hi
      exact ⟨k,fun _ => w⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  let f := fun i => choose (sel i)
  have get : ∀ i, i<H → Seen M H P i (f i) := fun i => choose_spec (sel i)
  have small : ∀ i, i<H → f i < 2*P*P*P := by
    intro i hi
    obtain ⟨d,p,y,z,hd,hp,hy,hz,_,eq⟩ := get i hi
    rw [eq]
    exact pack_lt (pack_lt (pack_lt hd hp) hy) hz
  obtain ⟨i,j,ij,jh,eq⟩ := pigeon _ _ f many small
  obtain ⟨d,p,y,z,_,hp,hy,hz,A,ei⟩ := get i (by omega)
  obtain ⟨d',p',y',z',_,hp',hy',hz',B,ej⟩ := get j jh
  rw [ei,ej] at eq
  unfold record at eq
  obtain ⟨e,ez⟩ := unpack hz hz' eq
  obtain ⟨e',ey⟩ := unpack hy hy' e
  obtain ⟨ed,ep⟩ := unpack hp hp' e'
  subst z'; subst y'; subst d'; subst p'
  have := splice (by omega) jh A B
  omega

#print axioms splice
#print axioms record_bound

structure Visit (M : Model) (H P i : Nat) (x : Nat → Int) (q : Nat → Nat)
    (l r : Nat) : Prop where
  ord : l ≤ r
  step : Step x l r
  cap : ∀ j, l ≤ j → j ≤ r+1 → q j < P
  start : x l = M.entry (q l)
  stop : x (r+1) = M.exit (q (r+1))
  edges : ∀ j, l ≤ j → j ≤ r → M.edge i i (x j) (q j) (x (j+1)) (q (j+1))
  extra : Extra M H (q l) (q (r+1))

theorem touched (v : Visit M H P i x q l r) (ih : i<H) (hh : 2≤H) :
    (∃ k, l ≤ k ∧ k ≤ r ∧ x k = M.a) ∧ (∃ k, l ≤ k ∧ k ≤ r ∧ x k = M.b) := by
  let j := if i=0 then 1 else 0
  have jh : j < H := by dsimp [j]; split <;> omega
  have diff : i≠j := by dsimp [j]; split <;> omega
  have lr := v.ord
  constructor
  · apply byContradiction
    intro miss
    apply v.extra j i jh ih (Ne.symm diff)
    rw [←v.start,←v.stop]
    apply route_of_interval (by omega)
    intro k lk kr
    exact M.localize _ _ _ _ _ _ _ _ (v.edges k lk (by omega))
      (.inr (fun eq => miss ⟨k,lk,by omega,eq⟩)) (.inl rfl)
  · apply byContradiction
    intro miss
    apply v.extra i j ih jh diff
    rw [←v.start,←v.stop]
    apply route_of_interval (by omega)
    intro k lk kr
    exact M.localize _ _ _ _ _ _ _ _ (v.edges k lk (by omega))
      (.inl rfl) (.inr (fun eq => miss ⟨k,lk,by omega,eq⟩))

theorem visit_record {s : Nat} (v : Visit M H P i x q l r)
    (split : DividesAt x l r M.a M.b M.c s ∨ DividesAt x l r M.b M.a M.c s) :
    ∃ k, Seen M H P i k := by
  have lr := v.ord
  have pl := v.cap l (by omega) (by omega)
  have pr := v.cap (r+1) (by omega) (by omega)
  rcases split with ⟨ls,sr,es,bef,aft⟩ | ⟨ls,sr,es,bef,aft⟩
  · refine ⟨_,0,q l,q s,q (r+1),by omega,pl,v.cap s ls (by omega),pr,
      ⟨v.extra,.inl ⟨rfl,?_⟩⟩,rfl⟩
    intro j
    unfold LeftHalf RightHalf
    rw [←v.start,←v.stop,←es]
    constructor
    · apply route_of_interval ls
      intro k lk ks
      exact M.localize _ _ _ _ _ _ _ _ (v.edges k lk (by omega))
        (.inl rfl) (.inr (bef k lk ks))
    · apply route_of_interval (by omega)
      intro k sk kr
      exact M.localize _ _ _ _ _ _ _ _ (v.edges k (by omega) (by omega))
        (.inr (aft k sk (by omega))) (.inl rfl)
  · refine ⟨_,1,q l,q s,q (r+1),by omega,pl,v.cap s ls (by omega),pr,
      ⟨v.extra,.inr ⟨rfl,?_⟩⟩,rfl⟩
    intro j
    unfold LeftHalf RightHalf
    rw [←v.start,←v.stop,←es]
    constructor
    · apply route_of_interval ls
      intro k lk ks
      exact M.localize _ _ _ _ _ _ _ _ (v.edges k lk (by omega))
        (.inr (bef k lk ks)) (.inl rfl)
    · apply route_of_interval (by omega)
      intro k sk kr
      exact M.localize _ _ _ _ _ _ _ _ (v.edges k (by omega) (by omega))
        (.inl rfl) (.inr (aft k sk (by omega)))

#print axioms touched
#print axioms visit_record

/- A sample is a list of chosen extra visits in temporal order.  Its clock
   timestamps are absolute. The positions x g are measured from group g,
   also between this visit and later ones. Each epoch avoids both markers. -/
structure Sample (M : Model) (R : Paths) (H P K E i : Nat) where
  q : Nat → Nat
  x : Nat → Nat → Int
  l : Nat → Nat
  r : Nat → Nat
  epoch : Nat → Nat
  epoch_lt : ∀ g, g<K → epoch g < E
  visit : ∀ g, g<K → Visit M H P i (x g) q (l g) (r g)
  ord : ∀ g h, g<h → h<K → r g < l h
  whole : ∀ g h, g<h → h<K → epoch g = epoch h → Along R (x g) q (l g) (l h)

variable {K E : Nat}
theorem sample_record (S : Sample M R H P K E i)
    (al : Joins R) (hh : 2≤H) (ih : i<H) (long : E*P<K)
    (ac : M.a + P < M.c) (cb : M.c + P < M.b)
    (safe : ∀ g, g<K → ¬ R (S.q (S.l g)) 0 (S.q (S.l g))) :
    ∃ k, Seen M H P i k := by
  have ub : ∀ g, g<K → S.q (S.l g)<P := by
    intro g gk
    have v := S.visit g gk
    have := v.ord
    exact v.cap _ (by omega) (by omega)
  obtain ⟨g,h,gh,hk,eq⟩ := pigeon K (E*P) (fun g => S.epoch g*P+S.q (S.l g)) long
    (fun g gk => pack_lt (S.epoch_lt g gk) (ub g gk))
  have gk : g<K := by omega
  obtain ⟨ee,same⟩ := unpack (ub g gk) (ub h hk) eq
  have v := S.visit g gk
  have ineq := S.ord g h gh hk
  have lr := v.ord
  obtain ⟨a,b⟩ := touched v ih hh
  have t := turning al (S.whole g h gh hk ee) (by omega) same (by omega) (by omega)
    v.step (P:=P) (fun j lj jr => v.cap j lj (by omega)) ac cb a b
  rcases t with ⟨_,first⟩ | ⟨_,second⟩ | closed
  · exact visit_record v (.inl first)
  · exact visit_record v (.inr second)
  · exact False.elim (safe _ gk closed)

theorem periodic_bound (al : Joins R) (hh : 2≤H) (long : E*P<K)
    (ac : M.a + P < M.c) (cb : M.c + P < M.b)
    (samples : ∀ i, i < H → ∃ S : Sample M R H P K E i,
      ∀ g, g<K → ¬ R (S.q (S.l g)) 0 (S.q (S.l g))) :
    H ≤ 2*P*P*P := by
  apply record_bound (M:=M)
  intro i ih
  obtain ⟨S,safe⟩ := samples i ih
  exact sample_record S al hh ih long ac cb safe

#print axioms sample_record
#print axioms periodic_bound

end
end Phase6B.FiniteRuns
