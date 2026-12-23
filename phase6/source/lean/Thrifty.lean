import Semantic
import Stack

/- Finite version of (B) for Boolean constant tables. A successful computation
   means an arbitrary finite walk. No restrictions on unsuccessful prefixes.
   The guard compilation for indegree two and the graph construction are separate. -/
namespace Phase6B.Thrifty
open Classical Phase6B.Semantic Phase6B.Stack
noncomputable section

structure BP (Q V : Type) where
  start : Q → Prop
  goal : Q → Prop
  edge : Q → Option V → (V → Bool) → Bool → Q → Prop

variable {Q V : Type} {G : BP Q V} {E : V → V → Prop} {z : V}
  {f g : V → Bool} {u v s t : Q} {a b T : Nat}

def ans (f : V → Bool) : Option V → Bool
  | none => false
  | some v => f v

def Step (G : BP Q V) (f : V → Bool) (u : Q) (x : Option V) (v : Q) : Prop :=
  ∃ name, G.edge u x name (ans f x) v

inductive Walks (G : BP Q V) (f : V → Bool) : Q → Q → Prop
  | refl {p} : Walks G f p p
  | cons {p q r x} : Step G f p x q → Walks G f q r → Walks G f p r

theorem glue (p : Walks G f s u) (q : Walks G f u t) : Walks G f s t := by
  induction p with
  | refl => exact q
  | cons e _ ih => exact .cons e (ih q)

def Accepts (G : BP Q V) (f : V → Bool) :=
  ∃ s t, G.start s ∧ Walks G f s t ∧ G.goal t

def Reliable (G : BP Q V) (z : V) :=
  ∀ f, Accepts G f → f z = true

/- Every real edge with an accepting prefix and suffix must use a true address.
   This states the condition on all successful walks including walks with cycles. -/
def Thrifty (G : BP Q V) (E : V → V → Prop) (z : V) :=
  ∀ f, f z = true → ∀ s u v t x name, G.start s → Walks G f s u →
    G.edge u (some x) name (f x) v → Walks G f v t → G.goal t →
    ∀ y, E y x → name y = f y

def Ancestors (E : V → V → Prop) (z : V) :=
  ∀ d : V → Prop, d z → (∀ x y, d x → E y x → d y) → ∀ x, d x

inductive Trail (G : BP Q V) (f : V → Bool) : Q → List Q → Q → Prop
  | refl {p} : Trail G f p [] p
  | cons {p q r x l} : Step G f p x q → Trail G f q l r → Trail G f p (p::l) r

theorem shorten {l : List Q} (p : Trail G f s l t) (nd : l.Nodup) (mem : u ∈ l) :
    ∃ l', l'.Nodup ∧ Trail G f u l' t := by
  induction p with
  | refl => exact False.elim (List.not_mem_nil mem)
  | cons h tr ih =>
    rcases List.mem_cons.mp mem with he | ht
    · subst u
      exact ⟨_,nd,.cons h tr⟩
    · exact ih (List.nodup_cons.mp nd).2 ht

theorem simple (p : Walks G f s t) : ∃ l, l.Nodup ∧ Trail G f s l t := by
  induction p with
  | refl => exact ⟨[],List.nodup_nil,.refl⟩
  | @cons s u t x h _ ih =>
    obtain ⟨l,nd,tr⟩ := ih
    by_cases mem : s ∈ l
    · exact shorten tr nd mem
    · exact ⟨s::l,List.nodup_cons.mpr ⟨mem,nd⟩,.cons h tr⟩

def Run (G : BP Q V) (f : V → Bool) (q : Nat → Q) (x : Nat → Option V)
    (a b : Nat) := ∀ j, a ≤ j → j < b → Step G f (q j) (x j) (q (j+1))

theorem trace {l : List Q} (p : Trail G f s l t) :
    ∃ (q : Nat → Q) (x : Nat → Option V), q 0=s ∧ q l.length=t ∧ Run G f q x 0 l.length := by
  induction p with
  | @refl p =>
    exact ⟨fun _ => p,fun _ => none,rfl,rfl,fun j _ hj => by simp at hj⟩
  | @cons p q t x l e _ ih =>
    obtain ⟨y,r,hs,ht,h⟩ := ih
    refine ⟨fun n => Nat.casesOn (motive:=fun _=>Q) n p y,fun n => Nat.casesOn (motive:=fun _=>Option V) n x r,rfl,ht,?_⟩
    intro j _ hj
    cases j with
    | zero =>
      change Step G f p x (y 0)
      rwa [hs]
    | succ j =>
      rw [List.length_cons] at hj
      exact h j (by omega) (by omega)

variable {q : Nat → Q} {x : Nat → Option V}

theorem follows (run : Run G f q x a b) (ab : a ≤ b) : Walks G f (q a) (q b) := by
  induction b with
  | zero =>
    rw [show a=0 by omega]
    exact .refl
  | succ j ih =>
    by_cases h : a=j+1
    · rw [h]
      exact .refl
    have left : Run G f q x a j := fun i h1 h2 => run i h1 (by omega)
    exact glue (ih left (by omega)) (.cons (run j (by omega) (by omega)) .refl)

theorem part (run : Run G f q x a b) {i j : Nat} (lo : a ≤ i) (hi : j ≤ b) :
    Run G f q x i j := fun k l r => run k (by omega) (by omega)

theorem replay (run : Run G f q x a b)
    (agree : ∀ v, Seen x a b (some v) → f v=g v) :
    Run G g q x a b := by
  intro i l r
  obtain ⟨name,e⟩ := run i l r
  refine ⟨name,?_⟩
  have eq : ans f (x i) = ans g (x i) := by
    cases h : x i with
    | none => rfl
    | some v => exact agree v ⟨i,l,r,h⟩
  rwa [← eq]

#print axioms simple
#print axioms replay

theorem local_address (tr : Thrifty G E z) (ft : f z=true)
    (ini : G.start (q 0)) (fin : G.goal (q T)) (run : Run G f q x 0 T)
    {n : Nat} (nt : n < T) {v : V} {name : V → Bool}
    (e : G.edge (q n) (some v) name (f v) (q (n+1))) :
    ∀ y, E y v → name y = f y := by
  have left := follows (part run (i:=0) (j:=n) (by omega) (by omega)) (by omega)
  have right := follows (part run (i:=n+1) (j:=T) (by omega) (by omega)) (by omega)
  exact tr f ft _ _ _ _ v name ini left e right fin

def flipAt (f : V → Bool) (v u : V) := if u=v then !(f u) else f u

theorem touches (sf : Reliable G z) (tr : Thrifty G E z) (anc : Ancestors E z)
    (ini : G.start (q 0)) (fin : G.goal (q T)) (run : Run G f q x 0 T) :
    ∀ v, Seen x 0 T (some v) := by
  have flip : ∀ v, ¬Seen x 0 T (some v) → Run G (flipAt f v) q x 0 T := by
    intro v hv
    apply replay run
    intro u hu
    have ne : u≠v := by
      intro e
      subst u
      exact hv hu
    simp [flipAt, ne]
  have ft := sf f ⟨_,_,ini,follows run (by omega),fin⟩
  apply anc (fun v => Seen x 0 T (some v))
  · apply Classical.byContradiction
    intro no
    have wrong := sf (flipAt f z) ⟨_,_,ini,follows (flip z no) (by omega),fin⟩
    simp [flipAt,ft] at wrong
  intro v y hv arc
  apply Classical.byContradiction
  intro no
  obtain ⟨i,il,ir,ei⟩ := hv
  have other := flip y no
  have gt := sf _ ⟨_,_,ini,follows other (by omega),fin⟩
  have unchanged : f v = flipAt f y v := by
    have ne : v ≠ y := fun he => no ⟨i,il,ir,he ▸ ei⟩
    simp [flipAt,ne]
  obtain ⟨name,e⟩ := run i il ir
  rw [ei] at e
  change G.edge (q i) (some v) name (f v) (q (i+1)) at e
  have h1 := local_address tr ft ini fin run ir e y arc
  rw [unchanged] at e
  have h2 := local_address tr gt ini fin other ir e y arc
  have bad := h1.symm.trans h2
  cases hl : f y <;> simp [flipAt,hl] at bad

#print axioms touches

def arcs (E : V → V → Prop) : Option V → Option V → Prop
  | some u, some v => E u v
  | _, _ => False

def Record (G : BP Q V) (E : V → V → Prop) (u v : Q) (J : List V)
    (f : V → Bool) :=
  ∃ (T : Nat) (q : Nat → Q) (x : Nat → Option V) (a b : Nat), G.start (q 0) ∧ G.goal (q T) ∧ Run G f q x 0 T ∧
    a ≤ b ∧ b ≤ T ∧ q a=u ∧ q b=v ∧
    ∀ y ∈ J, Boundary (arcs E) x a b (some y)

theorem splice {J : List V} (sf : Reliable G z) (tr : Thrifty G E z)
    (left : Record G E u v J f) (right : Record G E u v J g)
    (same : ∀ y, y ∉ J → f y = g y) : f=g := by
  obtain ⟨m,p,x,a,b,ini,fin,run,ab,bm,pa,pb,need⟩ := left
  obtain ⟨n,q,y,c,d,start,goal,other,cd,dn,qc,qd,_⟩ := right
  have ft := sf f ⟨_,_,ini,follows run (by omega),fin⟩
  have gt := sf g ⟨_,_,start,follows other (by omega),goal⟩
  have mid : Run G g p x a b := by
    apply replay (part run (by omega) bm)
    intro h hit
    exact same h (fun mem => (need h mem).1 hit)
  have pre : Walks G g (q 0) (p a) := by
    rw [pa,← qc]
    exact follows (part other (by omega) (by omega)) (by omega)
  have post : Walks G g (p b) (q n) := by
    rw [pb,← qd]
    exact follows (part other (by omega) (by omega)) (by omega)
  funext h
  by_cases mem : h ∈ J
  · obtain ⟨_,i,arc,hit⟩ := need h mem
    cases i with
    | none => exact False.elim arc
    | some i =>
      obtain ⟨j,h1,h2,eq⟩ := hit
      obtain ⟨name,e⟩ := run j (by omega) (by omega)
      rw [eq] at e
      change G.edge (p j) (some i) name (f i) (p (j+1)) at e
      have l := local_address tr ft ini fin run (n:=j) (by omega) e h arc
      have addr : f i = g i := same i (fun hm => (need _ hm).1 ⟨j,h1,h2,eq⟩)
      rw [addr] at e
      have before := glue pre (follows (part mid (i:=a) (j:=j) (by omega) (by omega)) h1)
      have after := glue (follows (part mid (i:=j+1) (j:=b) (by omega) (by omega))
        (by omega)) post
      have r := tr g gt _ _ _ _ _ _ start before e after goal h arc
      exact l.symm.trans r
  · exact same h mem

theorem bits_bound {J B : List V} (sf : Reliable G z) (tr : Thrifty G E z)
    (D : List (V → Bool)) (nd : D.Nodup)
    (recorded : ∀ f ∈ D, Record G E u v J f)
    (fixed : ∀ f ∈ D, ∀ g ∈ D, ∀ y, y ∉ J → y ∉ B → f y=g y) :
    D.length ≤ 2^B.length := by
  induction B generalizing D with
  | nil =>
    rw [List.length_nil,Nat.pow_zero]
    exact at_most_one D nd (fun f hf g hg =>
      splice sf tr (recorded f hf) (recorded g hg) (fun y hy => fixed f hf g hg y hy List.not_mem_nil))
  | cons x xs ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    have e : [true,false].length = 2 := rfl
    conv => rhs; lhs; rw [← e]
    apply cover_len D [true,false] (fun b f => f x=b)
    · intro f _
      exact ⟨f x,by cases f x <;> simp,rfl⟩
    intro b _
    apply ih _ (sel_nd nd _) (fun f hf => recorded f (sel_mem.mp hf).1)
    intro f hf g hg y h1 h2
    obtain ⟨m,ef⟩ := sel_mem.mp hf
    obtain ⟨n,eg⟩ := sel_mem.mp hg
    by_cases eq : y=x
    · subst y
      exact ef.trans eg.symm
    exact fixed f m g n y h1 (fun h => (List.mem_cons.mp h).elim eq h2)

#print axioms splice
#print axioms bits_bound

def layer (p : Nat → V) : Nat → List V
  | 0 => []
  | j+1 => p j :: layer p j

theorem layer_len (p : Nat → V) (w : Nat) : (layer p w).length=w := by
  induction w with
  | zero => rfl
  | succ i ih => simp [layer,ih]

theorem layer_mem {p : Nat → V} {w} {v : V} (h : v ∈ layer p w) :
    ∃ j < w, p j=v := by
  induction w with
  | zero => simp [layer] at h
  | succ i ih =>
    rw [layer,List.mem_cons] at h
    rcases h with e|l
    · exact ⟨i,by omega,e.symm⟩
    obtain ⟨j,hj,eq⟩ := ih l
    exact ⟨j,by omega,eq⟩

theorem layer_nd {p : Nat → V} {w} (h : Distinct p w) : (layer p w).Nodup := by
  induction w with
  | zero => exact List.nodup_nil
  | succ i ih =>
    rw [layer,List.nodup_cons]
    refine ⟨?_,ih (fun j hj k hk => h j (by omega) k (by omega))⟩
    intro m
    obtain ⟨j,hj,eq⟩ := layer_mem m
    have := h j (by omega) i (by omega) eq
    omega

theorem matchesCount (p : Nat → V) (w : Nat) (pred : V → Prop) :
    (select (layer p w) pred).length = card (fun j => pred (p j)) w := by
  induction w with
  | zero => rfl
  | succ i ih =>
    rw [layer,sel_cons,card]
    by_cases h : pred (p i)
    · simp [h,ih]
    · simp [h,ih]

theorem card_full {w : Nat} {P : Nat → Prop} (all : ∀ j < w, P j) : card P w=w := by
  induction w with
  | zero => rfl
  | succ i ih =>
    rw [card,if_pos (all i (by omega)),ih (fun j hj => all j (by omega))]

variable {w r H l : Nat} {P : Nat → Nat → V}

def tag (P : Nat → Nat → V) (i j : Nat) := some (P i j)

theorem record_exists (sf : Reliable G z) (tr : Thrifty G E z) (anc : Ancestors E z)
    (states : List Q) (sc : ∀ y, y ∈ states) (short : states.length < 2^H)
    (width : 2*r ≤ w) (pos : 0 < r) (size : l+3*r ≤ w)
    (nd : ∀ i ≤ H, Distinct (P i) w)
    (expand : Expands (arcs E) (tag P) w r H)
    (accept : Accepts G f) :
    ∃ u v i J, i < H ∧ J ∈ picks l (layer (P i) w) ∧ Record G E u v J f := by
  obtain ⟨s,t,ini,path,fin⟩ := accept
  obtain ⟨L,uniq,trail⟩ := simple path
  obtain ⟨q,x,h1,h2,run⟩ := trace trail
  subst s t
  have bound := Nat.lt_of_le_of_lt (list_bound uniq (r:=states) (fun y _ => sc y)) short
  have all := touches sf tr anc ini fin run
  have ports : ∀ i ≤ H, Distinct (tag P i) w := by
    intro i hi j hj k hk e
    exact nd i hi j hj k hk (Option.some.inj e)
  have cover : 2*r ≤ count x (tag P H) w 0 L.length := by
    unfold count tag
    rw [card_full (fun j _ => all (P H j))]
    exact width
  obtain ⟨i,a,b,hi,ab,bt,hit⟩ := dense_boundary pos ports cover bound expand
  let pred := fun v => Boundary (arcs E) x a b (some v)
  let good := select (layer (P i) w) pred
  have ng := sel_nd (layer_nd (nd i (by omega))) pred
  have num : l ≤ good.length := by
    have e : good.length = card (fun j => Boundary (arcs E) x a b (tag P i j)) w :=
      matchesCount (P i) w pred
    omega
  have take := List.take_sublist l good
  have len : (good.take l).length = l := by rw [List.length_take,Nat.min_eq_left num]
  have sub : good.take l ⊆ layer (P i) w := fun _ h =>
    (sel_mem.mp (List.take_subset _ _ h)).1
  obtain ⟨J,hJ,sJ⟩ := picks_find (ng.sublist take) sub
  rw [len] at hJ
  exact ⟨q a,q b,i,J,hi,hJ,_,q,x,a,b,ini,fin,run,ab,bt,rfl,rfl,
    fun y hy => (sel_mem.mp (List.take_subset _ _ (sJ hy))).2⟩

#print axioms record_exists

theorem finite_cover (sf : Reliable G z) (tr : Thrifty G E z) (anc : Ancestors E z)
    (states : List Q) (sc : ∀ y, y ∈ states) (short : states.length < 2^H)
    (width : 2*r ≤ w) (pos : 0 < r) (size : l+3*r ≤ w)
    (nd : ∀ i ≤ H, Distinct (P i) w)
    (expand : Expands (arcs E) (tag P) w r H)
    (base : List V) (nb : base.Nodup) (bc : ∀ y, y≠z → y ∈ base)
    (nz : ∀ i < H, ∀ j < w, P i j ≠ z)
    (D : List (V → Bool)) (nD : D.Nodup)
    (accepted : ∀ f ∈ D, Accepts G f) :
    D.length ≤ H * (states.length * (states.length *
      (choose w l * 2^(base.length-l)))) := by
  let marked := fun i u v f => ∃ J ∈ picks l (layer (P i) w), Record G E u v J f
  let first := fun i u f => ∃ v, marked i u v f
  let whereAt := fun i f => ∃ u, first i u f
  have cover : ∀ f ∈ D, ∃ i ∈ List.range H, whereAt i f := by
    intro f hf
    obtain ⟨u,v,i,J,hi,mem,defn⟩ :=
      record_exists sf tr anc states sc short width pos size nd expand (accepted f hf)
    exact ⟨i,List.mem_range.mpr hi,u,v,J,mem,defn⟩
  conv => rhs; lhs; rw [← List.length_range (n:=H)]
  apply cover_len D (List.range H) whereAt _ cover
  intro i hi
  let D1 := select D (whereAt i)
  apply cover_len D1 states (first i)
  · intro f hf
    obtain ⟨u,hu⟩ := (sel_mem.mp hf).2
    exact ⟨u,sc u,hu⟩
  intro u _
  let D2 := select D1 (first i u)
  apply cover_len D2 states (marked i u)
  · intro f hf
    obtain ⟨v,hv⟩ := (sel_mem.mp hf).2
    exact ⟨v,sc v,hv⟩
  intro v _
  let D3 := select D2 (marked i u v)
  have len : (picks l (layer (P i) w)).length = choose w l := by
    rw [picks_len,layer_len]
  rw [← len]
  apply cover_len D3 (picks l (layer (P i) w)) (Record G E u v)
  · exact fun f hf => (sel_mem.mp hf).2
  intro J hJ
  have il := List.mem_range.mp hi
  obtain ⟨nj,jl,sub⟩ := picks_good (layer_nd (nd i (by omega))) hJ
  have subBase : J ⊆ base := by
    intro v hv
    obtain ⟨j,hj,h⟩ := layer_mem (sub hv)
    exact bc v (h ▸ nz i il j hj)
  let D4 := select D3 (Record G E u v J)
  have incl : D4 ⊆ D := by
    intro f hf
    exact (sel_mem.mp (sel_mem.mp (sel_mem.mp (sel_mem.mp hf).1).1).1).1
  have lenRest : (select base (fun y => y ∉ J)).length = base.length - l := by
    rw [rest_len nb nj subBase,jl]
  rw [← lenRest]
  apply bits_bound sf tr D4 (sel_nd (sel_nd (sel_nd (sel_nd nD _) _) _) _)
    (fun f hf => (sel_mem.mp hf).2)
  intro f hf g hg y hy off
  by_cases eq : y=z
  · subst y
    exact (sf f (accepted f (incl hf))).trans (sf g (accepted g (incl hg))).symm
  exact False.elim (off (sel_mem.mpr ⟨bc y eq,hy⟩))

#print axioms finite_cover

def cube : List V → List (V → Bool)
  | [] => [fun _ => true]
  | y::ys => cube ys ++ (cube ys).map (fun h => flipAt h y)

theorem cube_size (B : List V) : (cube B).length=2^B.length := by
  induction B with
  | nil => rfl
  | cons x xs ih =>
    rw [cube,List.length_append,List.length_map,List.length_cons,Nat.pow_succ,ih]
    omega

theorem outside {B : List V} {f : V → Bool} (hf : f ∈ cube B) (x : V) (hx : x ∉ B) :
    f x=true := by
  induction B generalizing f with
  | nil =>
    simp [cube] at hf
    rw [hf]
  | cons y ys ih =>
    have ne : x ≠ y := fun he => hx (List.mem_cons.mpr (.inl he))
    have out : x ∉ ys := fun m => hx (List.mem_cons_of_mem _ m)
    rw [cube,List.mem_append] at hf
    rcases hf with h|h
    · exact ih h out
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    simp [flipAt,ne,ih hg out]

theorem twice (f : V → Bool) (x : V) : flipAt (flipAt f x) x = f := by
  funext y
  by_cases h : y=x <;> simp [flipAt,h]

theorem cube_nd {B : List V} (nd : B.Nodup) : (cube B).Nodup := by
  induction B with
  | nil => simp [cube]
  | cons y ys ih =>
    obtain ⟨ne,no⟩ := List.nodup_cons.mp nd
    have nj := ih no
    rw [cube]
    apply List.pairwise_append.mpr
    refine ⟨nj, List.pairwise_map.mpr ?_,?_⟩
    · apply List.Pairwise.imp _ nj
      intro a b n eq
      have e : flipAt a y=flipAt b y := eq
      apply n
      rw [← twice a y, e, twice]
    intro a ha b hb eq
    obtain ⟨d,hd,h⟩ := List.mem_map.mp hb
    have v := outside ha y ne
    rw [eq,← h] at v
    simp [flipAt,outside hd y ne] at v

theorem choose_weight (n k : Nat) : choose n k * 16^k ≤ 17^n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [Phase6B.Semantic.choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Phase6B.Semantic.choose,Nat.pow_zero,Nat.mul_one]
      exact Nat.pow_pos (by decide)
    | succ k =>
      have p := Nat.mul_le_mul_right 16 (ih k)
      have q := ih (k+1)
      rw [Phase6B.Semantic.choose,Nat.add_mul,Nat.pow_succ 16 k,← Nat.mul_assoc,← Nat.mul_assoc,
        Nat.pow_succ 17 n]
      rw [Nat.pow_succ 16 k,← Nat.mul_assoc] at q
      omega

theorem choose_small (r : Nat) : choose (64*r) (61*r) ≤ 2^(20*r) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a:=16) (n:=61*r) (by decide))
  refine Nat.le_trans (choose_weight _ _) ?_
  have base : 17^64 ≤ 2^20 * 16^61 := by decide
  rw [Nat.pow_mul 17, Nat.pow_mul 2, Nat.pow_mul 16,← Nat.mul_pow]
  exact Nat.pow_le_pow_left base _

theorem height_exp {r : Nat} (pos : 0 < r) : 64*r ≤ 2^(6*r) := by
  cases r with
  | zero => omega
  | succ n =>
    clear pos
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.mul_succ 6 (n+1),Nat.pow_add]
      have := Nat.mul_le_mul_right 64 ih
      change _ ≤ 2^(6*(n+1))*64
      omega

#print axioms cube_nd
#print axioms choose_small

theorem exponential (sf : Reliable G z) (tr : Thrifty G E z) (anc : Ancestors E z)
    (states : List Q) (sc : ∀ y, y ∈ states)
    (pos : 0 < r) (nd : ∀ i ≤ 64*r, Distinct (P i) (64*r))
    (expand : Expands (arcs E) (tag P) (64*r) r (64*r))
    (base : List V) (nb : base.Nodup) (bc : ∀ y, y≠z → y ∈ base) (no : z ∉ base)
    (nz : ∀ i < 64*r, ∀ j < 64*r, P i j ≠ z)
    (complete : ∀ f, f z=true → Accepts G f) :
    2^(17*r) < states.length := by
  apply Nat.lt_of_not_ge
  intro small
  have pow : ∀ a b : Nat, a < b → 2^a < 2^b := by
    intro a b h
    have gain := Nat.pow_le_pow_right (n:=2) (by decide) (show a+1 ≤ b by omega)
    rw [Nat.pow_succ] at gain
    have : 0 < 2^a := Nat.pow_pos (by decide)
    omega
  have short := Nat.lt_of_le_of_lt small (pow _ (64*r) (by omega))
  have large : 64*r ≤ base.length := by
    have hi := layer_nd (nd 0 (by omega))
    have sub : layer (P 0) (64*r) ⊆ base := by
      intro y h
      obtain ⟨j,hj,eq⟩ := layer_mem h
      exact bc y (eq ▸ nz 0 (by omega) j hj)
    have := list_bound hi sub
    rwa [layer_len] at this
  have bound := finite_cover (l:=61*r) sf tr anc states sc short (by omega) pos (by omega)
    nd expand base nb bc nz (cube base) (cube_nd nb) (fun f hf => complete f (outside hf z no))
  rw [cube_size] at bound
  have upper := Nat.le_trans bound (Nat.mul_le_mul (height_exp pos) (Nat.mul_le_mul small
    (Nat.mul_le_mul small (Nat.mul_le_mul_right _ (choose_small r)))))
  simp only [← Nat.pow_add] at upper
  exact (Nat.not_lt_of_ge upper) (pow _ _ (by omega))

#print axioms exponential

end
end Phase6B.Thrifty
